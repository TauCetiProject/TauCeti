/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.TopCohomology
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.KoszulComplex.Depth

/-!
# Acyclicity of the Newton complex outside the top degree

Let `φ` be a Laurent polynomial in `n` variables over a commutative ring, with Newton filtration
`F_a`, associated graded ring `gr` (`TauCeti.LaurentRing.NewtonGraded`) and cone algebra
`A = ⋃_a F_a`. The *Newton complex* is the twisted de Rham complex `d + dφ ∧` of the torus with
coefficients in `A`: the Koszul complex of the twisted Euler operators
`D_i = θ_i + θ_i(φ)` acting on `A` (`TauCeti.LaurentRing.newtonConeTwistedEuler`). Its top
cohomology is computed in `TauCeti.Algebra.MvPolynomial.Laurent.Newton.TopCohomology`.

This file proves that if the leading forms `G_1, …, G_n ∈ gr` of the Euler derivatives `θ_i φ`
(`TauCeti.LaurentRing.newtonEulerForm`) form a weakly regular sequence, then the Newton complex is
exact in every degree `q ≠ n`
(`TauCeti.LaurentRing.koszulCocycles_newtonConeTwistedEuler_le_koszulCoboundaries`). When `φ` is
convenient, `A` is the whole Laurent ring, so the twisted de Rham complex
`(Ω^•(T), d + dφ ∧)` of the torus `T` itself is exact outside degree `n`
(`TauCeti.LaurentRing.IsConvenient.koszulCocycles_twistedEuler_le_koszulCoboundaries`). By
Kouchnirenko's theorem the leading forms are regular when `Δ(φ)` is full dimensional and `φ` is
Newton-nondegenerate; that theorem is not proved here.

## Proof

The symbol `σ_a : F_a → gr_a` turns the Newton complex into its associated graded complex: the
symbol of `D_i f` is `G_i σ(f)` (`TauCeti.LaurentRing.newtonSymbol_twistedEuler`), so the
associated graded complex is the Koszul complex of the multiplications by the `G_i` on `gr`, which
is exact below degree `n` when the `G_i` are weakly regular
(`TauCeti.koszulCocycles_le_koszulCoboundaries_of_isWeaklyRegular`). Let `ω` be a cocycle of
degree `q < n` with coefficients in `F_b`. The symbols of its coefficients form a cocycle of the
graded complex, hence the differential of a graded cochain `τ`, which may be taken homogeneous of
degree `b - 1`. Lifting `τ` monomial by monomial to a cochain `η` with coefficients in `F_{b-1}`,
the cocycle `ω - d η` has coefficients in `F_{<b}`. Each `F_b` being finite dimensional, this
descent reaches `0` after finitely many steps, so `ω` is a coboundary.

## Main results

* `TauCeti.LaurentRing.koszulCocycles_newtonConeTwistedEuler_le_koszulCoboundaries`: under weak
  regularity of the leading forms, the Newton complex is exact outside degree `n`.
* `TauCeti.LaurentRing.IsConvenient.koszulCocycles_twistedEuler_le_koszulCoboundaries`: for a
  convenient `φ`, so is the twisted de Rham complex of the torus.

## References

* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997),
  §§2–4, for the comparison of the Newton complex with its associated graded complex.
* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2.
-/

public section

open AddMonoidAlgebra Finset

namespace TauCeti.LaurentRing

variable {R K : Type*} [CommRing R] [LinearOrder K] {φ : LaurentRing R K}

open NewtonGraded

/-- The Newton complex, viewed in the Laurent ring, is the twisted de Rham complex. -/
private theorem coe_koszulCochainDifferential_newtonConeTwistedEuler
    (ω : Finset K → ↥(⨆ a, newtonFiltration φ a)) (J : Finset K) :
    (koszulCochainDifferential (newtonConeTwistedEuler φ) ω J : LaurentRing R K) =
      koszulCochainDifferential (twistedEuler φ) (fun J ↦ (ω J : LaurentRing R K)) J :=
  (congr_fun (koszulCochainDifferential_comp (⨆ a, newtonFiltration φ a).subtype
    (fun j ↦ LinearMap.ext fun f ↦ coe_newtonConeTwistedEuler_apply j f) ω) J).symm

variable (φ) in
/-- The multiplications by the leading forms of the Euler derivatives, as a family of
endomorphisms of `gr`. -/
private noncomputable abbrev newtonEulerFormSMul (i : K) :
    Module.End (NewtonGraded φ) (NewtonGraded φ) :=
  newtonEulerForm φ i • 1

/-- **The symbol of the twisted de Rham differential.** If every coefficient of `ω` lies in `F_b`,
the degree-`b + 1` symbols of the coefficients of `d ω` are the Koszul differential, for the
multiplications by the leading forms, of the degree-`b` symbols of the coefficients of `ω`. -/
private theorem proj_toGr_koszulCochainDifferential_twistedEuler {ω : Finset K → LaurentRing R K}
    {b : ℝ} (hω : ∀ J, ω J ∈ newtonFiltration φ b) (J : Finset K) :
    GradedAlgebra.proj (newtonGradedPiece φ) (b + 1)
        (toGr φ (koszulCochainDifferential (twistedEuler φ) ω J)) =
      koszulCochainDifferential (newtonEulerFormSMul φ)
        (fun J ↦ GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (ω J))) J := by
  simp only [koszulCochainDifferential_apply, map_sum, map_zsmul_unit,
    proj_toGr_twistedEuler _ (hω _), LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul]

/-- Taking homogeneous components commutes with the Koszul differential of the leading forms, up
to the shift by one. -/
private theorem koszulCochainDifferential_newtonEulerFormSMul_proj (τ : Finset K → NewtonGraded φ)
    (b : ℝ) (J : Finset K) :
    koszulCochainDifferential (newtonEulerFormSMul φ)
        (fun J ↦ GradedAlgebra.proj (newtonGradedPiece φ) (b - 1) (τ J)) J =
      GradedAlgebra.proj (newtonGradedPiece φ) b
        (koszulCochainDifferential (newtonEulerFormSMul φ) τ J) := by
  simp only [koszulCochainDifferential_apply, map_sum, map_zsmul_unit, LinearMap.smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_comm (newtonEulerForm φ _), proj_mul_newtonEulerForm]

/-- The symbols of the coefficients of a cocycle of the Newton complex with coefficients in
`F_b` form a cocycle of the Koszul complex of the multiplications by the leading forms. -/
private theorem proj_toGr_mem_koszulCocycles_newtonEulerFormSMul {q : ℕ} {b : ℝ}
    {ω : Finset K → ↥(⨆ a, newtonFiltration φ a)}
    (hω : ω ∈ koszulCocycles (newtonConeTwistedEuler φ) q)
    (hb : ∀ J, (ω J : LaurentRing R K) ∈ newtonFiltration φ b) :
    (fun J ↦ GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (ω J))) ∈
      koszulCocycles (newtonEulerFormSMul φ) q := by
  rw [mem_koszulCocycles] at hω
  refine (mem_koszulCocycles _).2 ⟨mem_koszulCochains.2 fun J hJ ↦ ?_, funext fun J ↦ ?_⟩
  · simp [mem_koszulCochains.1 hω.1 J hJ]
  · rw [← proj_toGr_koszulCochainDifferential_twistedEuler hb,
      ← coe_koszulCochainDifferential_newtonConeTwistedEuler, hω.2]
    simp

/-- **Lifting a homogeneous graded cochain.** If every coefficient of `τ` is homogeneous of degree
`b - 1`, then the twisted de Rham differential of its monomial lift has coefficients in `F_b`,
whose symbols are the coefficients of the Koszul differential of `τ` for the leading forms. -/
private theorem koszulCochainDifferential_twistedEuler_ofGr {τ : Finset K → NewtonGraded φ}
    {b : ℝ} (hτ : ∀ J, τ J ∈ newtonGradedPiece φ (b - 1)) (J : Finset K) :
    koszulCochainDifferential (twistedEuler φ) (fun J ↦ ofGr φ (τ J)) J ∈ newtonFiltration φ b ∧
      GradedAlgebra.proj (newtonGradedPiece φ) b
          (toGr φ (koszulCochainDifferential (twistedEuler φ) (fun J ↦ ofGr φ (τ J)) J)) =
        koszulCochainDifferential (newtonEulerFormSMul φ) τ J := by
  have hF : ∀ J, ofGr φ (τ J) ∈ newtonFiltration φ (b - 1) := fun J ↦
    ofGr_mem_newtonFiltration (hτ J)
  refine ⟨?_, ?_⟩
  · rw [koszulCochainDifferential_apply]
    refine sum_mem fun j _ ↦ ?_
    rw [Units.smul_def]
    exact zsmul_mem (by simpa using twistedEuler_mem_newtonFiltration j (hF (J.erase j))) _
  · have := proj_toGr_koszulCochainDifferential_twistedEuler hF J
    rw [sub_add_cancel] at this
    rw [this]
    simp_rw [toGr_ofGr, TauCeti.GradedAlgebra.proj_of_mem_same (hτ _)]

variable {n : ℕ} (e : Fin n ≃ K)
  (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ)
    (List.ofFn fun j ↦ newtonEulerForm φ (e j)))
include hreg

/-- **The graded step of the descent.** Under weak regularity of the leading forms, a cocycle of
the Newton complex of degree `q < n` with coefficients in `F_b` differs by a coboundary from a
cocycle with coefficients in `F_{<b}`. -/
private theorem exists_sub_mem_koszulCoboundaries_newtonConeTwistedEuler {q : ℕ} (hq : q < n)
    {b : ℝ} {ω : Finset K → ↥(⨆ a, newtonFiltration φ a)}
    (hω : ω ∈ koszulCocycles (newtonConeTwistedEuler φ) q)
    (hb : ∀ J, (ω J : LaurentRing R K) ∈ newtonFiltration φ b) :
    ∃ ω' ∈ koszulCocycles (newtonConeTwistedEuler φ) q,
      (∀ J, (ω' J : LaurentRing R K) ∈ newtonFiltrationLT φ b) ∧
        ω - ω' ∈ koszulCoboundaries (newtonConeTwistedEuler φ) q := by
  -- the symbols `σ` of the coefficients of `ω` form a graded cocycle, hence a graded coboundary
  have hσ := koszulCocycles_le_koszulCoboundaries_of_isWeaklyRegular (newtonEulerForm φ) e hreg
    hq (proj_toGr_mem_koszulCocycles_newtonEulerFormSMul hω hb)
  cases q with
  | zero =>
    rw [koszulCoboundaries_zero, Submodule.mem_bot] at hσ
    refine ⟨ω, hω, fun J ↦ ?_, by rw [sub_self]; exact zero_mem _⟩
    exact (mem_newtonFiltrationLT_iff_proj_toGr_eq_zero (hb J)).2 (congr_fun hσ J)
  | succ p =>
    obtain ⟨τ, hτ, hdτ⟩ := (mem_koszulCoboundaries_succ _).1 hσ
    -- the homogeneous component `τ'` of `τ` of degree `b - 1`, and its lift `η`
    set τ' : Finset K → NewtonGraded φ :=
      fun J ↦ GradedAlgebra.proj (newtonGradedPiece φ) (b - 1) (τ J) with hτ'_def
    have hτ'mem : ∀ J, τ' J ∈ newtonGradedPiece φ (b - 1) := fun J ↦
      TauCeti.GradedAlgebra.proj_mem _ _ _
    set η : Finset K → ↥(⨆ a, newtonFiltration φ a) := fun J ↦
      ⟨ofGr φ (τ' J), Submodule.mem_iSup_of_mem (b - 1) (ofGr_mem_newtonFiltration (hτ'mem J))⟩
    have hdη : koszulCochainDifferential (newtonConeTwistedEuler φ) η ∈
        koszulCoboundaries (newtonConeTwistedEuler φ) (p + 1) :=
      (mem_koszulCoboundaries_succ _).2 ⟨η, mem_koszulCochains.2 fun J hJ ↦ Subtype.ext <| by
        simp [η, τ', mem_koszulCochains.1 hτ J hJ], rfl⟩
    refine ⟨ω - koszulCochainDifferential (newtonConeTwistedEuler φ) η,
      sub_mem hω (koszulCoboundaries_le_koszulCocycles _
        (fun i j _ ↦ commute_newtonConeTwistedEuler i j) _ hdη), fun J ↦ ?_,
      by rwa [sub_sub_cancel]⟩
    -- the coefficients of `d η` lie in `F_b`, with the same symbols as those of `ω`
    obtain ⟨hdηF, hproj⟩ := koszulCochainDifferential_twistedEuler_ofGr hτ'mem J
    have hηc : (fun J ↦ ofGr φ (τ' J)) = fun J ↦ (η J : LaurentRing R K) := rfl
    rw [hηc, ← coe_koszulCochainDifferential_newtonConeTwistedEuler] at hdηF hproj
    rw [hτ'_def, koszulCochainDifferential_newtonEulerFormSMul_proj, hdτ,
      TauCeti.GradedAlgebra.proj_of_mem_same (TauCeti.GradedAlgebra.proj_mem _ _ _)] at hproj
    rw [Pi.sub_apply, Submodule.coe_sub,
      mem_newtonFiltrationLT_iff_proj_toGr_eq_zero (sub_mem (hb J) hdηF), map_sub, map_sub, hproj,
      sub_self]

/-- **The Newton complex is exact outside the top degree.** Suppose that the leading forms of the
Euler derivatives `θ_i φ`, enumerated by `e : Fin n ≃ K`, form a weakly regular sequence on the
associated graded ring of the Newton filtration. Then every cocycle of degree `q ≠ n` of the
Koszul complex of the twisted Euler operators `θ_i + θ_i(φ)` on the cone algebra is a coboundary. -/
theorem koszulCocycles_newtonConeTwistedEuler_le_koszulCoboundaries {q : ℕ} (hq : q ≠ n) :
    koszulCocycles (newtonConeTwistedEuler φ) q ≤
      koszulCoboundaries (newtonConeTwistedEuler φ) q := by
  have : Fintype K := Fintype.ofEquiv _ e
  rcases Nat.lt_or_gt_of_ne hq with hq | hq
  · intro ω hω
    obtain ⟨b, hb⟩ := exists_forall_mem_newtonFiltration_of_mem_iSup fun J ↦ (ω J).property
    -- descend along the Newton filtration
    refine newtonFiltration_induction
      (P := fun W ↦ ∀ ω ∈ koszulCocycles (newtonConeTwistedEuler φ) q,
        (∀ J, (ω J : LaurentRing R K) ∈ W) → ω ∈ koszulCoboundaries (newtonConeTwistedEuler φ) q)
      (fun ω _ hω ↦ ?_) (fun b ih ω hω hb ↦ ?_) b ω hω hb
    · rw [show ω = 0 from funext fun J ↦ Subtype.ext ((Submodule.mem_bot R).1 (hω J))]
      exact zero_mem _
    · obtain ⟨ω', hω', hlt, hdiff⟩ :=
        exists_sub_mem_koszulCoboundaries_newtonConeTwistedEuler e hreg hq hω hb
      obtain ⟨c, hcb, hc⟩ := exists_lt_forall_mem_newtonFiltration hlt
      simpa using add_mem hdiff (ih c hcb ω' hω' hc)
  · intro ω hω
    have h := (mem_koszulCocycles _).1 hω |>.1
    rw [koszulCochains_eq_bot (by rwa [← Fintype.card_congr e, Fintype.card_fin]),
      Submodule.mem_bot] at h
    rw [h]
    exact zero_mem _

/-- **The twisted de Rham complex of the torus is exact outside the top degree**, for a
convenient `φ`. If `φ` is convenient and the leading forms of the Euler derivatives `θ_i φ`,
enumerated by `e : Fin n ≃ K`, form a weakly regular sequence on the associated graded ring of the
Newton filtration, then every closed form of degree `q ≠ n` of `(Ω^•(T), d + dφ ∧)`, written in
the basis `dlog x_J`, is exact. -/
theorem IsConvenient.koszulCocycles_twistedEuler_le_koszulCoboundaries (hφ : IsConvenient φ)
    {q : ℕ} (hq : q ≠ n) :
    koszulCocycles (twistedEuler φ) q ≤ koszulCoboundaries (twistedEuler φ) q := by
  have hA := hφ.iSup_newtonFiltration_eq_top
  intro ω hω
  rw [mem_koszulCocycles] at hω
  -- `ω` has coefficients in the cone algebra, which is the whole Laurent ring
  set ωA : Finset K → ↥(⨆ a, newtonFiltration φ a) := fun J ↦ ⟨ω J, hA ▸ Submodule.mem_top⟩
  have hωA : ωA ∈ koszulCocycles (newtonConeTwistedEuler φ) q := by
    refine (mem_koszulCocycles _).2 ⟨mem_koszulCochains.2 fun J hJ ↦ Subtype.ext ?_,
      funext fun J ↦ Subtype.ext ?_⟩
    · exact mem_koszulCochains.1 hω.1 J hJ
    · rw [coe_koszulCochainDifferential_newtonConeTwistedEuler]
      exact congr_fun hω.2 J
  have h := koszulCocycles_newtonConeTwistedEuler_le_koszulCoboundaries e hreg hq hωA
  have hω' : ω = fun J ↦ (ωA J : LaurentRing R K) := rfl
  cases q with
  | zero =>
    rw [koszulCoboundaries_zero, Submodule.mem_bot] at h
    rw [hω', h, koszulCoboundaries_zero]
    exact Submodule.mem_bot _ |>.2 (funext fun _ ↦ rfl)
  | succ p =>
    obtain ⟨η, hη, hdη⟩ := (mem_koszulCoboundaries_succ _).1 h
    refine (mem_koszulCoboundaries_succ _).2 ⟨fun J ↦ (η J : LaurentRing R K),
      mem_koszulCochains.2 fun J hJ ↦ by simp [mem_koszulCochains.1 hη J hJ], funext fun J ↦ ?_⟩
    rw [← coe_koszulCochainDifferential_newtonConeTwistedEuler, hdη]

end TauCeti.LaurentRing
