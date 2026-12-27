/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Hecke
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.AwayFromLevel

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Equal multiplicities of split Hecke eigenparts on residue images

Let `E` be a CM field, `w` a family of distinct, pairwise non-conjugate finite places of `E`, and
`ρ` a family of representations of the finite adelic unitary group `G_f` of rank `n` over `E`.
For a residue-group action `τ` on the principal-level invariants at `w` and an element `e` of the
residue group algebra (in particular, the good-label idempotent `e₀`), the simultaneous Hecke
algebra away from `w` acts on the image `range (τ.asAlgebraHom e)`
(`TauCeti.heckeAlgebraAwayFromLevelOnResidueImage`).

When the residue image `range (τ.asAlgebraHom e)` is spanned by its intersections with the split
Hecke eigenparts (`TauCeti.splitHeckeEigenPart`), any Hecke operator away from `w` that acts on
`range (τ.asAlgebraHom e)` as `1` on the `q`-eigenpart and `0` on every other eigenpart has trace
equal to the dimension of `range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart ⊥ ρ j q`
(`TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_eq_finrank`). Consequently, if every
simultaneous Hecke operator away from `w` has the same trace on two finite-dimensional residue
images `range (τ.asAlgebraHom e)` and `range (τ'.asAlgebraHom e')` over a field of characteristic
zero, then every eigensystem `q` occurs with the same multiplicity in both
(`TauCeti.finrank_range_inf_splitHeckeEigenPart_eq`). Over an algebraically closed field with a
star involution, invariant anisotropic sesquilinear forms supply the spanning hypothesis
automatically (`TauCeti.finrank_range_inf_splitHeckeEigenPart_eq_of_sesquilinearForm`).

## Main results

* `TauCeti.asAlgebraHom_apply_mem_splitHeckeEigenPart`: split Hecke eigenparts are stable under
  the residue group algebra.
* `TauCeti.iSup_range_inf_splitHeckeEigenPart_eq`: when eigenparts span the principal-level
  invariants, their intersections with `range (τ.asAlgebraHom e)` span `range (τ.asAlgebraHom e)`.
* `TauCeti.trace_heckeAlgebraAwayFromLevelOnResidueImage_eq_finrank`: the trace of a separating
  Hecke operator on `range (τ.asAlgebraHom e)` is the dimension of the `q`-eigenpart there.
* `TauCeti.finrank_range_inf_splitHeckeEigenPart_eq`: equal traces of the simultaneous Hecke
  algebra on two residue images imply equal multiplicities of every split Hecke eigensystem.
* `TauCeti.range_inf_splitHeckeEigenPart_eq_bot_iff`: an eigensystem occurs in one residue image
  if and only if it occurs in the other.
* `TauCeti.finrank_range_inf_splitHeckeEigenPart_eq_of_sesquilinearForm` and
  `TauCeti.range_inf_splitHeckeEigenPart_eq_bot_iff_of_sesquilinearForm`: the same conclusions
  when invariant anisotropic sesquilinear forms supply the eigenpart decomposition.

## Attribution

Adapted from `New.Data.principalRep_mem_eigenPart` in
`grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean` and
`New.Data.trace_heckeOnGood_eq_finrank`, `New.Data.finrank_goodForms_inf_eigenPart_eq`, and
`New.Data.goodForms_inf_eigenPart_eq_bot_of_eq_bot` in
`grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Matrix Module NumberField Representation
open TauCeti.finiteAdelicUnitaryGroup TauCeti.integralAdelicUnitaryGroup

namespace TauCeti

section Representation

variable {E σ : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {R κ : Type*} [CommRing R] {V : κ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)] (ρ : ∀ k, Representation R (finiteAdelicUnitaryGroup E (Fin n)) (V k))
  {j : κ}
  (τ : Representation R (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype)))
  (hτ : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
    (g : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype),
    (τ (residuePi E (Fin n) w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E (Fin n)) v)
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

include hτ hw hconj in
/-- Each split Hecke eigenpart of the principal-level invariants is stable under the residue group
algebra action. -/
theorem asAlgebraHom_apply_mem_splitHeckeEigenPart
    {p : HeightOneSpectrum (𝓞 E) × ℕ → R}
    {y : invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype)}
    (hy : y ∈ splitHeckeEigenPart (w := w) ⊥ ρ j p)
    (e : MonoidAlgebra R (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))) :
    τ.asAlgebraHom e y ∈ splitHeckeEigenPart (w := w) ⊥ ρ j p := by
  rw [mem_splitHeckeEigenPart_iff] at hy ⊢
  intro x
  have hcomm := commute_heckeAlgebraAwayFromLevel_residue_asAlgebraHom ρ τ hτ hw hconj
    (splitHeckeAwayFromLevel ⊥ ρ x) e
  have hact := LinearMap.congr_fun hcomm.eq y
  simp only [mul_apply_eq_comp] at hact
  rw [hact, hy x, map_smul]

include hτ hw hconj in
/-- When the split Hecke eigenparts span the principal-level invariants, their intersections with
the image of a residue group algebra element `e` span that image. -/
theorem iSup_range_inf_splitHeckeEigenPart_eq
    (hspan : ⨆ p, splitHeckeEigenPart (w := w) ⊥ ρ j p = ⊤)
    (e : MonoidAlgebra R (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))) :
    ⨆ p, LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j p =
      LinearMap.range (τ.asAlgebraHom e) := by
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) ?_
  calc LinearMap.range (τ.asAlgebraHom e)
      = Submodule.map (τ.asAlgebraHom e) (⨆ p, splitHeckeEigenPart (w := w) ⊥ ρ j p) := by
        rw [hspan, LinearMap.range_eq_map]
    _ = ⨆ p, Submodule.map (τ.asAlgebraHom e) (splitHeckeEigenPart (w := w) ⊥ ρ j p) :=
        Submodule.map_iSup _ _
    _ ≤ ⨆ p, LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j p := by
        refine iSup_mono fun p _ h ↦ ?_
        rcases h with ⟨y, hy, rfl⟩
        exact ⟨LinearMap.mem_range_self _ y,
          asAlgebraHom_apply_mem_splitHeckeEigenPart ρ τ hτ hw hconj hy e⟩

end Representation

section Field

variable {E σ : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : σ → HeightOneSpectrum (𝓞 E)}
  {𝕜 κ : Type*} [Field 𝕜] {V : κ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module 𝕜 (V k)] (ρ : ∀ k, Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) (V k))
  {j j' : κ}
  (τ : Representation 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
    (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype)))
  (hτ : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
    (g : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
    ∀ v : invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype),
    (τ (residuePi E (Fin n) w g) v : V j) = ρ j (g : finiteAdelicUnitaryGroup E (Fin n)) v)
  (hw : Function.Injective w) (hconj : ∀ i l, (w i).conjPlace ≠ w l)

open scoped Classical in
include hτ hw hconj in
/-- **Trace of a separating Hecke operator on a residue image.** Suppose the residue image
`range (τ.asAlgebraHom e)` is finite-dimensional and spanned by its intersections with the split
Hecke eigenparts. If `T` in the simultaneous Hecke algebra away from `w` acts on each
`range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart ⊥ ρ j d` as `1` for `d = q` and `0` for `d ≠ q`,
then its trace on `range (τ.asAlgebraHom e)` is the dimension of the `q`-eigenpart in that image. -/
theorem trace_heckeAlgebraAwayFromLevelOnResidueImage_eq_finrank
    (e : MonoidAlgebra 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (LinearMap.range (τ.asAlgebraHom e))]
    (hspan : ⨆ p, LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j p =
      LinearMap.range (τ.asAlgebraHom e))
    {T : (residueLevel E (Fin n) w ⊥).heckeAlgebraAwayFromLevel
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ}
    {q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜}
    (hT : ∀ d, ∀ y ∈ LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j d,
      T.val j y = if d = q then y else 0) :
    LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
        (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) =
      finrank 𝕜 (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) := by
  have h_le : LinearMap.range (τ.asAlgebraHom e) ≤
      (splitHeckeEigenPart (w := w) ⊥ ρ j q).comap (T.val j) := by
    rw [← hspan]
    refine iSup_le fun d y hy ↦ ?_
    rw [Submodule.mem_comap, hT d y hy]
    split_ifs with hd
    · exact hd ▸ hy.2
    · exact zero_mem _
  let p := (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q).comap
    (LinearMap.range (τ.asAlgebraHom e)).subtype
  have h_proj : LinearMap.IsProj p
      (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) := by
    refine ⟨fun y ↦ Submodule.mem_inf.2
      ⟨(heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T y).property, ?_⟩,
      fun y hy ↦ Subtype.ext ?_⟩
    · rw [Submodule.subtype_apply, coe_heckeAlgebraAwayFromLevelOnResidueImage_apply]
      exact h_le y.property
    · rw [coe_heckeAlgebraAwayFromLevelOnResidueImage_apply, hT q y hy, ite_eq_left rfl]
  have : Module.Free 𝕜 p := Module.Free.of_divisionRing 𝕜 p
  have : Module.Free 𝕜
      (LinearMap.ker (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T)) :=
    Module.Free.of_divisionRing 𝕜
      (LinearMap.ker (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T))
  rw [LinearMap.IsProj.trace h_proj,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left :
      LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q ≤
        LinearMap.range (τ.asAlgebraHom e))).finrank_eq]

/-- Only finitely many split Hecke eigenparts meet a finite-dimensional submodule nontrivially. -/
private theorem finite_setOf_inf_splitHeckeEigenPart_ne_bot
    (N : Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype)))
    [FiniteDimensional 𝕜 N] :
    {d | N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j d ≠ ⊥}.Finite := by
  have hind : iSupIndep fun d ↦ (N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j d).comap N.subtype := by
    rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hdisj := (iSupIndep_def.1 (iSupIndep_splitHeckeEigenPart (w := w) ⊥ ρ j) d)
    have hx2' : (x : invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype)) ∈
        ⨆ (e) (_ : e ≠ d), splitHeckeEigenPart (w := w) ⊥ ρ j e := by
      have hmap : (⨆ (e) (_ : e ≠ d),
          (N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j e).comap N.subtype).map N.subtype ≤
          ⨆ (e) (_ : e ≠ d), splitHeckeEigenPart (w := w) ⊥ ρ j e := by
        simp only [Submodule.map_iSup]
        exact iSup₂_mono fun e _ ↦ (Submodule.map_comap_le N.subtype _).trans inf_le_right
      exact hmap (Submodule.mem_map_of_mem hx2)
    exact Subtype.ext (Submodule.disjoint_def.1 hdisj x.val hx1.2 hx2')
  have hfin := Submodule.finite_ne_bot_of_iSupIndep hind
  refine hfin.subset fun d hd hbot ↦ hd ?_
  have hmap : Submodule.map N.subtype ((N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j d).comap N.subtype) =
      N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j d :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_left)
  rw [← hmap, hbot, Submodule.map_bot]

/-- **Equal multiplicities from equal Hecke traces.** Over a field of characteristic zero, suppose
that the residue images `range (τ.asAlgebraHom e)` and `range (τ'.asAlgebraHom e')` are
finite-dimensional and each is spanned by its intersections with the split Hecke eigenparts. If
every element of the simultaneous Hecke algebra away from `w` has the same trace on both residue
images, then every split Hecke eigensystem `q` occurs with the same multiplicity in both. -/
theorem finrank_range_inf_splitHeckeEigenPart_eq [CharZero 𝕜]
    (τ' : Representation 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype)))
    (hτ' : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
      (g : finiteAdelicUnitaryGroup E (Fin n)) ∈
        supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype),
      (τ' (residuePi E (Fin n) w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E (Fin n)) v)
    (e e' : MonoidAlgebra 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (LinearMap.range (τ.asAlgebraHom e))]
    [FiniteDimensional 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))]
    (hspan : ⨆ p, LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j p =
      LinearMap.range (τ.asAlgebraHom e))
    (hspan' : ⨆ p, LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' p =
      LinearMap.range (τ'.asAlgebraHom e'))
    (htrace : ∀ T : (residueLevel E (Fin n) w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) =
        LinearMap.trace 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' T))
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) :
    finrank 𝕜 (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) =
      finrank 𝕜 (LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' q :
        Submodule 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))) := by
  classical
  let F : Finset (HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) :=
    ((finite_setOf_inf_splitHeckeEigenPart_ne_bot ρ (LinearMap.range (τ.asAlgebraHom e))).union
      (finite_setOf_inf_splitHeckeEigenPart_ne_bot ρ
        (LinearMap.range (τ'.asAlgebraHom e')))).toFinset
  obtain ⟨T, hT⟩ := exists_heckeAlgebraAwayFromLevel_apply_splitHeckeEigenPart_eq_ite ⊥ ρ q F
  have hproj {k : κ}
      (N : Submodule 𝕜 (invariants ((ρ k).comp (residueLevel E (Fin n) w ⊥).subtype)))
      (hF : ∀ d ∉ F, N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ k d = ⊥)
      (d : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) (y)
      (hy : y ∈ N ⊓ splitHeckeEigenPart (w := w) ⊥ ρ k d) :
      T.val k y = if d = q then y else 0 := by
    by_cases hd : d ∈ F
    · exact hT k d (Finset.mem_insert_of_mem hd) y hy.2
    · have hy0 : y = 0 := (Submodule.mem_bot 𝕜).1 ((hF d hd).le hy)
      simp [hy0]
  have hEq := htrace T
  rw [trace_heckeAlgebraAwayFromLevelOnResidueImage_eq_finrank ρ τ hτ hw hconj e hspan
        (hproj _ fun d hd ↦ by
          by_contra hne
          exact hd ((Set.Finite.mem_toFinset _).2 (Or.inl hne))),
      trace_heckeAlgebraAwayFromLevelOnResidueImage_eq_finrank ρ τ' hτ' hw hconj e' hspan'
        (hproj _ fun d hd ↦ by
          by_contra hne
          exact hd ((Set.Finite.mem_toFinset _).2 (Or.inr hne)))] at hEq
  exact Nat.cast_injective hEq

/-- Under the hypotheses of `TauCeti.finrank_range_inf_splitHeckeEigenPart_eq`, an eigensystem
occurs in `range (τ.asAlgebraHom e)` if and only if it occurs in `range (τ'.asAlgebraHom e')`. -/
theorem range_inf_splitHeckeEigenPart_eq_bot_iff [CharZero 𝕜]
    (τ' : Representation 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype)))
    (hτ' : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
      (g : finiteAdelicUnitaryGroup E (Fin n)) ∈
        supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype),
      (τ' (residuePi E (Fin n) w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E (Fin n)) v)
    (e e' : MonoidAlgebra 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (LinearMap.range (τ.asAlgebraHom e))]
    [FiniteDimensional 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))]
    (hspan : ⨆ p, LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j p =
      LinearMap.range (τ.asAlgebraHom e))
    (hspan' : ⨆ p, LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' p =
      LinearMap.range (τ'.asAlgebraHom e'))
    (htrace : ∀ T : (residueLevel E (Fin n) w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) =
        LinearMap.trace 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' T))
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) :
    (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) = ⊥ ↔
      (LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' q :
        Submodule 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))) = ⊥ := by
  have hfin : FiniteDimensional 𝕜
      (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have hfin' : FiniteDimensional 𝕜
      (LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' q :
        Submodule 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_range_inf_splitHeckeEigenPart_eq ρ τ hτ hw hconj τ' hτ' e e' hspan hspan' htrace q]

/-- **Equal multiplicities from equal Hecke traces and invariant sesquilinear forms.** Over an
algebraically closed field of characteristic zero with a star involution, if `ρ j` and `ρ j'` have
finite-dimensional principal-level spaces carrying invariant anisotropic sesquilinear forms `B` and
`B'`, then equal traces of the simultaneous Hecke algebra away from `w` on
`range (τ.asAlgebraHom e)` and `range (τ'.asAlgebraHom e')` imply equal multiplicities of every
split Hecke eigensystem `q`. -/
theorem finrank_range_inf_splitHeckeEigenPart_eq_of_sesquilinearForm
    [CharZero 𝕜] [StarRing 𝕜] [IsAlgClosed 𝕜]
    (τ' : Representation 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype)))
    (hτ' : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
      (g : finiteAdelicUnitaryGroup E (Fin n)) ∈
        supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype),
      (τ' (residuePi E (Fin n) w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E (Fin n)) v)
    (e e' : MonoidAlgebra 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))]
    [FiniteDimensional 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))]
    (B : V j →ₗ⋆[𝕜] V j →ₗ[𝕜] 𝕜)
    (hB : ∀ y ∈ invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype), B y y = 0 → y = 0)
    (hρ : ∀ g x y, B (ρ j g x) (ρ j g y) = B x y)
    (B' : V j' →ₗ⋆[𝕜] V j' →ₗ[𝕜] 𝕜)
    (hB' : ∀ y ∈ invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype), B' y y = 0 → y = 0)
    (hρ' : ∀ g x y, B' (ρ j' g x) (ρ j' g y) = B' x y)
    (htrace : ∀ T : (residueLevel E (Fin n) w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) =
        LinearMap.trace 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' T))
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) :
    finrank 𝕜 (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) =
      finrank 𝕜 (LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' q :
        Submodule 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))) :=
  finrank_range_inf_splitHeckeEigenPart_eq ρ τ hτ hw hconj τ' hτ' e e'
    (iSup_range_inf_splitHeckeEigenPart_eq ρ τ hτ hw hconj
      (iSup_splitHeckeEigenPart_eq_top ⊥ ρ j B hB hρ) e)
    (iSup_range_inf_splitHeckeEigenPart_eq ρ τ' hτ' hw hconj
      (iSup_splitHeckeEigenPart_eq_top ⊥ ρ j' B' hB' hρ') e')
    htrace q

/-- Under the hypotheses of
`TauCeti.finrank_range_inf_splitHeckeEigenPart_eq_of_sesquilinearForm`, an eigensystem `q` occurs
in `range (τ.asAlgebraHom e)` if and only if it occurs in `range (τ'.asAlgebraHom e')`. -/
theorem range_inf_splitHeckeEigenPart_eq_bot_iff_of_sesquilinearForm
    [CharZero 𝕜] [StarRing 𝕜] [IsAlgClosed 𝕜]
    (τ' : Representation 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E)))
      (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype)))
    (hτ' : ∀ (g : integralAdelicUnitaryGroup E (Fin n)),
      (g : finiteAdelicUnitaryGroup E (Fin n)) ∈
        supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace}) →
      ∀ v : invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype),
      (τ' (residuePi E (Fin n) w g) v : V j') = ρ j' (g : finiteAdelicUnitaryGroup E (Fin n)) v)
    (e e' : MonoidAlgebra 𝕜 (∀ i, GL (Fin n) (ResidueField ((w i).adicCompletionIntegers E))))
    [FiniteDimensional 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))]
    [FiniteDimensional 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))]
    (B : V j →ₗ⋆[𝕜] V j →ₗ[𝕜] 𝕜)
    (hB : ∀ y ∈ invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype), B y y = 0 → y = 0)
    (hρ : ∀ g x y, B (ρ j g x) (ρ j g y) = B x y)
    (B' : V j' →ₗ⋆[𝕜] V j' →ₗ[𝕜] 𝕜)
    (hB' : ∀ y ∈ invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype), B' y y = 0 → y = 0)
    (hρ' : ∀ g x y, B' (ρ j' g x) (ρ j' g y) = B' x y)
    (htrace : ∀ T : (residueLevel E (Fin n) w ⊥).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      LinearMap.trace 𝕜 (LinearMap.range (τ.asAlgebraHom e))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ hτ hw hconj e T) =
        LinearMap.trace 𝕜 (LinearMap.range (τ'.asAlgebraHom e'))
          (heckeAlgebraAwayFromLevelOnResidueImage ρ τ' hτ' hw hconj e' T))
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) :
    (LinearMap.range (τ.asAlgebraHom e) ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j q :
        Submodule 𝕜 (invariants ((ρ j).comp (residueLevel E (Fin n) w ⊥).subtype))) = ⊥ ↔
      (LinearMap.range (τ'.asAlgebraHom e') ⊓ splitHeckeEigenPart (w := w) ⊥ ρ j' q :
        Submodule 𝕜 (invariants ((ρ j').comp (residueLevel E (Fin n) w ⊥).subtype))) = ⊥ :=
  range_inf_splitHeckeEigenPart_eq_bot_iff ρ τ hτ hw hconj τ' hτ' e e'
    (iSup_range_inf_splitHeckeEigenPart_eq ρ τ hτ hw hconj
      (iSup_splitHeckeEigenPart_eq_top ⊥ ρ j B hB hρ) e)
    (iSup_range_inf_splitHeckeEigenPart_eq ρ τ' hτ' hw hconj
      (iSup_splitHeckeEigenPart_eq_top ⊥ ρ j' B' hB' hρ') e')
    htrace q

end Field

end TauCeti
