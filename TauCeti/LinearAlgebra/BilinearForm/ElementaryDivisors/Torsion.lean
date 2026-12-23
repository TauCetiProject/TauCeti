/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.Length

import TauCeti.RingTheory.Length

/-!
# Alternating pairings on modules of finite length over a principal ideal domain

Let `R` be a principal ideal domain, `N` a finitely generated `R`-module, and
`b : N →ₗ[R] N →ₗ[R] Q` an alternating bilinear map with zero left radical. Assume that `Q` has
this property: if every scalar that kills `q` also kills `q'`, then `q'` is a multiple of `q`.
Then `N` has finite length (`LinearMap.SeparatingLeft.isArtinian`), and `N` is isomorphic to
`L × L` for some `R`-module `L`
(`LinearMap.IsAlt.exists_linearEquiv_prod_self`). So the elementary divisors of `N` come in pairs,
the length of `N` is even (`LinearMap.IsAlt.even_length`), and the cardinality of `N` is a square
(`LinearMap.IsAlt.isSquare_natCard`).

The condition on `Q` holds for `K ⧸ R`, where `K` is the fraction field of `R`
(`IsFractionRing.mem_span_singleton_of_forall_smul_eq_zero`). So the results apply to pairings
with values in `K ⧸ R` (`LinearMap.IsAlt.exists_linearEquiv_prod_self_of_isFractionRing`).

The induction step splits off a hyperbolic plane: the span of `x` and `y` below. Take `x` whose
annihilator is the annihilator of `N`, and `y` such that `b x y` has the same annihilator as `x`
(`LinearMap.SeparatingLeft.exists_smul_apply_eq_zero_iff`). Then `N` is the direct sum of
`R ∙ x`, `R ∙ y` and the common kernel of `b · x` and `b · y`
(`LinearMap.IsAlt.bijective_coprod`), and `b` has zero left radical on that kernel
(`LinearMap.IsAlt.separatingLeft_compl₁₂`). Both steps need of `x` and `y` only that
`Ann(b x y) = Ann(x)` and `Ann(x) ⊆ Ann(y)`.

## Main results

* `LinearMap.SeparatingLeft.isTorsion`: a pairing with zero left radical into a torsion module
  makes the left module torsion.
* `LinearMap.SeparatingLeft.isArtinian`: under the condition on `Q`, `N` is Artinian.
* `LinearMap.IsAlt.exists_linearEquiv_prod_prod`: the splitting `N ≃ ((R ∙ x) × (R ∙ x)) × W`.
* `LinearMap.IsAlt.exists_linearEquiv_prod_self`: `N ≃ L × L`.
* `IsFractionRing.mem_span_singleton_of_forall_smul_eq_zero`: `K ⧸ R` satisfies the condition on
  `Q`.
* `LinearMap.IsAlt.exists_linearEquiv_prod_self_of_isFractionRing`: `N ≃ L × L` for a pairing
  with values in `K ⧸ R`.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*,
  Ann. of Math. 150 (1999), 1109–1149.
-/

public section

universe u v w

namespace LinearMap

open Submodule

variable {R : Type u} {N : Type v} {Q : Type w} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] {b : N →ₗ[R] N →ₗ[R] Q}

/-- **A value with the annihilator of `x`.** Let `R` be a principal ideal domain and `N` a finitely
generated `R`-module. If `b : M →ₗ[R] N →ₗ[R] Q` has zero left radical, then for each `x : M` some
`y : N` satisfies: a scalar kills `b x y` exactly when it kills `x`. -/
theorem SeparatingLeft.exists_smul_apply_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M]
    [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N] {b : M →ₗ[R] N →ₗ[R] Q}
    (hb : b.SeparatingLeft) (x : M) : ∃ y, ∀ r : R, r • b x y = 0 ↔ r • x = 0 := by
  obtain ⟨⟨_, y, rfl⟩, hy⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator R (range (b x))
  refine ⟨y, fun r ↦ ?_⟩
  have h : r • b x y = 0 ↔ ∀ n : N, r • b x n = 0 := by
    simpa [Module.mem_annihilator, Subtype.ext_iff] using SetLike.ext_iff.mp hy r
  simp_rw [h, ← map_smul₂]
  exact ⟨fun h ↦ hb _ h, fun h z ↦ by rw [h, map_zero₂]⟩

variable {x y : N}

/-- Let `b` be alternating. Assume that a scalar kills `b x y` exactly when it kills `x`, and every
scalar that kills `x` kills `y`. If `a • x + c • y + w = 0` and `b w x = b w y = 0`, then
`a • x = 0` and `c • y = 0`. -/
theorem IsAlt.smul_eq_zero_of_add_mem (hb : b.IsAlt) (hxy : ∀ r : R, r • b x y = 0 ↔ r • x = 0)
    (hx : ∀ r : R, r • x = 0 → r • y = 0) {a c : R} {w : N}
    (hw : w ∈ ker (b.flip x) ⊓ ker (b.flip y)) (h : a • x + c • y + w = 0) :
    a • x = 0 ∧ c • y = 0 := by
  rw [mem_inf, mem_ker, mem_ker, flip_apply, flip_apply] at hw
  have h₁ : a • b x y = 0 := by
    simpa [hb.self_eq_zero, hw] using congr(b $h y)
  have h₂ : c • b x y = 0 := by
    simpa [hb.self_eq_zero, hw, ← hb.neg x y] using congr(b $h x)
  exact ⟨(hxy a).1 h₁, hx c ((hxy c).1 h₂)⟩

/-- Let `b` be alternating, and assume of `Q`: if every scalar that kills `q` also kills `q'`, then
`q' ∈ R ∙ q`. Assume that a scalar kills `b x y` exactly when it kills `x`, and every scalar that
kills `x` kills `y`. Then each `z : N` has scalars `a, c` such that `z - (a • x + c • y)`
lies in the common kernel of `b · x` and `b · y`. -/
theorem IsAlt.exists_sub_smul_add_smul_mem (hb : b.IsAlt)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q)
    (hxy : ∀ r : R, r • b x y = 0 ↔ r • x = 0) (hx : ∀ r : R, r • x = 0 → r • y = 0)
    (z : N) : ∃ a c : R, z - (a • x + c • y) ∈ ker (b.flip x) ⊓ ker (b.flip y) := by
  have hle (u : N) (hu : ∀ r : R, r • x = 0 → r • u = 0) (r : R) (hr : r • b x y = 0) :
      r • b z u = 0 := by
    rw [← map_smul, hu r ((hxy r).1 hr), map_zero]
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (hQ _ _ (hle x fun _ h ↦ h))
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hQ _ _ (hle y hx))
  refine ⟨a, -c, ?_⟩
  simp [hb.self_eq_zero, ← hb.neg x y, ha, hc]

/-- Let `b` be alternating, and assume of `Q`: if every scalar that kills `q` also kills `q'`, then
`q' ∈ R ∙ q`. Assume that a scalar kills `b x y` exactly when it kills `x`, and every scalar that
kills `x` kills `y`. Then the sum map from `R ∙ x`, `R ∙ y` and the common kernel of `b · x`
and `b · y` to `N` is bijective. -/
theorem IsAlt.bijective_coprod (hb : b.IsAlt)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q)
    (hxy : ∀ r : R, r • b x y = 0 ↔ r • x = 0) (hx : ∀ r : R, r • x = 0 → r • y = 0) :
    Function.Bijective ((R ∙ x).subtype.coprod
      ((R ∙ y).subtype.coprod (ker (b.flip x) ⊓ ker (b.flip y)).subtype)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun z ↦ ?_⟩
  · rintro ⟨⟨_, hu⟩, ⟨_, hv⟩, ⟨w, hw⟩⟩ h
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
    simp only [coprod_apply, Submodule.subtype_apply, ← add_assoc] at h
    obtain ⟨h₁, h₂⟩ := hb.smul_eq_zero_of_add_mem hxy hx hw h
    rw [h₁, h₂, zero_add, zero_add] at h
    simp [h₁, h₂, h]
  · obtain ⟨a, c, h⟩ := hb.exists_sub_smul_add_smul_mem hQ hxy hx z
    exact ⟨(⟨a • x, smul_mem _ _ (mem_span_singleton_self x)⟩,
      ⟨c • y, smul_mem _ _ (mem_span_singleton_self y)⟩, ⟨_, h⟩), by simp; abel⟩

/-- Let `b` be alternating with zero left radical, and assume of `Q`: if every scalar that kills `q`
also kills `q'`, then `q' ∈ R ∙ q`. Assume that a scalar kills `b x y` exactly when it kills `x`,
and every scalar that kills `x` kills `y`. Then the restriction of `b` to the common kernel
of `b · x` and `b · y` has zero left radical. -/
theorem IsAlt.separatingLeft_compl₁₂ (hb : b.IsAlt) (hsep : b.SeparatingLeft)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q)
    (hxy : ∀ r : R, r • b x y = 0 ↔ r • x = 0) (hx : ∀ r : R, r • x = 0 → r • y = 0) :
    (b.compl₁₂ (ker (b.flip x) ⊓ ker (b.flip y)).subtype
      (ker (b.flip x) ⊓ ker (b.flip y)).subtype).SeparatingLeft := by
  rintro ⟨z, hz⟩ h
  rw [Submodule.mk_eq_zero]
  refine hsep z fun n ↦ ?_
  obtain ⟨a, c, hn⟩ := hb.exists_sub_smul_add_smul_mem hQ hxy hx n
  rw [mem_inf, mem_ker, mem_ker, flip_apply, flip_apply] at hz
  simpa [hz, sub_eq_zero] using h ⟨_, hn⟩

/-- **Zero left radical into a torsion module.** Let `N` be a finitely generated `R`-module and `Q`
a torsion `R`-module. If `b : M →ₗ[R] N →ₗ[R] Q` has zero left radical, then `M` is torsion. -/
theorem SeparatingLeft.isTorsion {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R N]
    {b : M →ₗ[R] N →ₗ[R] Q} (hQ : Module.IsTorsion R Q) (hb : b.SeparatingLeft) :
    Module.IsTorsion R M := by
  intro x
  have hT : Module.IsTorsion R (range (b x)) := fun q ↦ by
    obtain ⟨a, ha⟩ := @hQ q
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨d, hd, hd0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  refine ⟨⟨d, hd0⟩, hb _ fun n ↦ ?_⟩
  have h := congr(Subtype.val $((Submodule.mem_annihilator.mp hd) ⟨b x n, n, rfl⟩ mem_top))
  simpa using h

/-- **Finite length.** Let `R` be a principal ideal domain, `M` and `N` finitely generated
`R`-modules, and `b : M →ₗ[R] N →ₗ[R] Q` with zero left radical. Assume of `Q`: if every scalar
that kills `q` also kills `q'`, then `q' ∈ R ∙ q`. Then `M` is Artinian. -/
theorem SeparatingLeft.isArtinian {M : Type*} [AddCommGroup M] [Module R M] [IsDomain R]
    [IsPrincipalIdealRing R] [Module.Finite R M] [Module.Finite R N] {b : M →ₗ[R] N →ₗ[R] Q}
    (hb : b.SeparatingLeft) (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q) :
    IsArtinian R M := by
  by_cases hR : IsField R
  · let := hR.toField
    infer_instance
  have hT : Module.IsTorsion R Q := fun q ↦ by
    by_contra h
    have h0 (r : R) (hr : r • q = 0) : r = 0 :=
      by_contra fun hr0 ↦ h ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, hr⟩
    refine hR ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (hQ (a • q) q fun r hr ↦ by
      rw [(mul_eq_zero.mp (h0 (r * a) (by rw [mul_smul, hr]))).resolve_right ha, zero_smul])
    refine ⟨c, ?_⟩
    rw [mul_comm, ← sub_eq_zero]
    exact h0 _ (by rw [sub_smul, mul_smul, hc, one_smul, sub_self])
  exact (isFiniteLength_iff_isNoetherian_isArtinian.mp (hb.isTorsion hT).isFiniteLength).2

/-- **Splitting off two isomorphic cyclic summands.** Let `R` be a principal ideal domain, `N` a
nontrivial finitely generated `R`-module, and `b` alternating with zero left radical. Assume of `Q`:
if every scalar that kills `q` also kills `q'`, then `q' ∈ R ∙ q`. Then there are `x ≠ 0` and a
submodule `W` such that the restriction of `b` to `W` has zero left radical and
`N ≃ₗ[R] ((R ∙ x) × (R ∙ x)) × W`. -/
theorem IsAlt.exists_linearEquiv_prod_prod [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R N] [Nontrivial N] (hb : b.IsAlt) (hsep : b.SeparatingLeft)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q) :
    ∃ (x : N) (W : Submodule R N), x ≠ 0 ∧ (b.compl₁₂ W.subtype W.subtype).SeparatingLeft ∧
      Nonempty (N ≃ₗ[R] ((R ∙ x) × (R ∙ x)) × W) := by
  obtain ⟨x, hker⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator R N
  have hx (r : R) (hr : r • x = 0) (z : N) : r • z = 0 :=
    Module.mem_annihilator.mp (hker ▸ (mem_ker.mpr hr : r ∈ ker _)) z
  obtain ⟨y, hxy⟩ := hsep.exists_smul_apply_eq_zero_iff x
  have hxy' (r : R) (hr : r • x = 0) : r • y = 0 := hx r hr y
  have hyx : Ideal.torsionOf R N y = Ideal.torsionOf R N x := by
    ext r
    simp only [Ideal.mem_torsionOf_iff]
    exact ⟨fun h ↦ (hxy r).1 (by rw [← map_smul, h, map_zero]), hxy' r⟩
  let e : (R ∙ y) ≃ₗ[R] R ∙ x := (Ideal.quotTorsionOfEquivSpanSingleton R N y).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hyx ≪≫ₗ Ideal.quotTorsionOfEquivSpanSingleton R N x
  refine ⟨x, _, fun h0 ↦ ?_, hb.separatingLeft_compl₁₂ hsep hQ hxy hxy', ⟨?_⟩⟩
  · obtain ⟨z, hz⟩ := exists_ne (0 : N)
    exact hz (by simpa using hx 1 (by rw [h0, smul_zero]) z)
  · exact (LinearEquiv.ofBijective _ (hb.bijective_coprod hQ hxy hxy')).symm ≪≫ₗ
      (LinearEquiv.prodAssoc R _ _ _).symm ≪≫ₗ
      ((LinearEquiv.refl R _).prodCongr e).prodCongr (LinearEquiv.refl R _)

/-- **An alternating pairing with zero left radical pairs the elementary divisors.** Let `R` be a
principal ideal domain, `N` a finitely generated `R`-module, and `b` alternating with zero left
radical. Assume of `Q`: if every scalar that kills `q` also kills `q'`, then `q' ∈ R ∙ q`.
Then `N ≃ₗ[R] L × L` for some `R`-module `L`. -/
theorem IsAlt.exists_linearEquiv_prod_self [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R N] (hb : b.IsAlt) (hsep : b.SeparatingLeft)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q) :
    ∃ (L : Type v) (_ : AddCommGroup L) (_ : Module R L), Nonempty (N ≃ₗ[R] L × L) := by
  induction hn : Module.length R N using WellFoundedLT.induction generalizing N with
  | _ n ih =>
  have : IsArtinian R N := hsep.isArtinian hQ
  rcases subsingleton_or_nontrivial N with hN | hN
  · exact ⟨PUnit, _, _, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  obtain ⟨x, W, hx0, hW, ⟨e⟩⟩ := hb.exists_linearEquiv_prod_prod hsep hQ
  have : Nontrivial (R ∙ x) := nontrivial_span_singleton hx0
  have hlen : Module.length R N =
      Module.length R (R ∙ x) + Module.length R (R ∙ x) + Module.length R W := by
    simp [e.length_eq]
  have hlt : Module.length R W < n :=
    hn ▸ hlen ▸ ENat.lt_add_left (Module.length_ne_top) (by simpa using Module.length_pos)
  obtain ⟨L, _, _, ⟨f⟩⟩ := ih _ hlt (b := b.compl₁₂ W.subtype W.subtype)
    (fun z ↦ by simpa using hb.self_eq_zero z) hW rfl
  exact ⟨(R ∙ x) × L, _, _,
    ⟨e ≪≫ₗ (LinearEquiv.refl R _).prodCongr f ≪≫ₗ LinearEquiv.prodProdProdComm R _ _ _ _⟩⟩

/-- Let `R` be a principal ideal domain, `N` a finitely generated `R`-module, and `b`
alternating with zero left radical. Assume of `Q`: if every scalar that kills `q` also kills `q'`,
then `q' ∈ R ∙ q`. Then the length of `N` is even. -/
theorem IsAlt.even_length [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N]
    (hb : b.IsAlt) (hsep : b.SeparatingLeft)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q) :
    Even (Module.length R N) := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := hb.exists_linearEquiv_prod_self hsep hQ
  rw [e.length_eq, Module.length_prod]
  exact ⟨_, rfl⟩

/-- Let `R` be a principal ideal domain, `N` a finitely generated `R`-module, and `b`
alternating with zero left radical. Assume of `Q`: if every scalar that kills `q` also kills `q'`,
then `q' ∈ R ∙ q`. Then `Nat.card N` is a square. -/
theorem IsAlt.isSquare_natCard [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N]
    (hb : b.IsAlt) (hsep : b.SeparatingLeft)
    (hQ : ∀ q q' : Q, (∀ r : R, r • q = 0 → r • q' = 0) → q' ∈ R ∙ q) :
    IsSquare (Nat.card N) := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := hb.exists_linearEquiv_prod_self hsep hQ
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]
  exact IsSquare.mul_self _

end LinearMap

namespace IsFractionRing

open Submodule

variable {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- **`K ⧸ R` satisfies the condition on `Q`.** Let `R` be a principal ideal domain with fraction
field `K`. If every scalar that kills `q : K ⧸ R` also kills `q'`, then `q' ∈ R ∙ q`. -/
theorem mem_span_singleton_of_forall_smul_eq_zero {q q' : K ⧸ (1 : Submodule R K)}
    (h : ∀ r : R, r • q = 0 → r • q' = 0) : q' ∈ R ∙ q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  obtain ⟨u, v, huv⟩ := (num_den_reduced R x).isCoprime
  have hd := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) (den R x).prop
  have hx := (div_eq_iff hd).mp (mk'_num_den' R x)
  have hy : (den R x : R) • Submodule.Quotient.mk (p := (1 : Submodule R K)) y = 0 := h _ <| by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_one, Algebra.smul_def]
    exact ⟨_, hx.trans (mul_comm _ _)⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_one,
    Algebra.smul_def] at hy
  obtain ⟨e, he⟩ := hy
  have huv' := congr(algebraMap R K $huv)
  rw [map_add, map_mul, map_mul, map_one] at huv'
  refine mem_span_singleton.mpr ⟨e * u, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_one]
  refine ⟨-(e * v), mul_left_cancel₀ hd ?_⟩
  rw [Algebra.smul_def, map_neg, map_mul, map_mul]
  linear_combination -algebraMap R K e * huv' - he + algebraMap R K e * algebraMap R K u * hx

end IsFractionRing

namespace LinearMap.IsAlt

variable {R : Type u} {K : Type v} {N : Type w} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup N] [Module R N]

/-- **Alternating pairings with values in `K ⧸ R`.** Let `R` be a principal ideal domain with
fraction field `K`, `N` a finitely generated `R`-module, and
`b : N →ₗ[R] N →ₗ[R] K ⧸ R` alternating with zero left radical. Then `N ≃ₗ[R] L × L` for some
`R`-module `L`. -/
theorem exists_linearEquiv_prod_self_of_isFractionRing [Module.Finite R N]
    {b : N →ₗ[R] N →ₗ[R] K ⧸ (1 : Submodule R K)} (hb : b.IsAlt) (hsep : b.SeparatingLeft) :
    ∃ (L : Type w) (_ : AddCommGroup L) (_ : Module R L), Nonempty (N ≃ₗ[R] L × L) :=
  hb.exists_linearEquiv_prod_self hsep fun _ _ ↦
    IsFractionRing.mem_span_singleton_of_forall_smul_eq_zero

end LinearMap.IsAlt
