/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree

/-!
# Cohomology of the coordinate ring of a torsor

Let `H` be a bialgebra over `R`, and let `A` be a commutative `H`-comodule algebra with an algebra
`B` that acts by coinvariants. Let `A` be faithfully flat over `B`, and let the Galois map
`A ⊗[B] A → A ⊗[R] H` be bijective. This file proves that the Hochschild cohomology of `A` vanishes
in positive degrees. If `H` is commutative, the hypotheses say that `Spec A → Spec B` is a torsor
for the affine monoid scheme `G = Spec H`.

The proof is descent along `B → A`. The tensor product of the Hochschild complex of `A` with `A`
over `B` is the Hochschild complex of `A ⊗[B] A`. By the Galois map this comodule is the cofree
comodule `A ⊗[R] H`, which has no cohomology in positive degrees.

For a closed subgroup `N` of an affine group `G` such that `G → G/N` is a torsor with affine base,
this says that the coordinate ring of `G` is acyclic for `N`. This is the input to compute the
cohomology of `N` by induction to `G`.

## Main results

* `TauCeti.ComoduleAlgebra.exactAt_hochschildComplex_succ_baseChange_iff`: exactness in positive
  degrees descends along faithfully flat extensions of the coinvariant algebra.
* `TauCeti.ComoduleAlgebra.exactAt_hochschildComplex_succ_of_bijective_galoisMap`: the Hochschild
  complex of `A` is exact in positive degrees.
* `TauCeti.ComoduleAlgebra.isZero_cohomology_succ_of_bijective_galoisMap`: the positive
  cohomology vanishes.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.5 and I.5.
* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math. 72
  (1990), 167–195.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule TauCeti.Comodule.Cohomology

namespace TauCeti.ComoduleAlgebra

universe u v w x

noncomputable section

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
variable {A : Type (max v w)} [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
variable {B : Type x} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- The Hochschild cochains, with the universe of the coefficients fixed. -/
private abbrev Cochains (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]
    (M : Type (max v w)) [AddCommGroup M] [Module R M] (n : ℕ) : Type (max v w) :=
  hochschildCochains.{u, v, max v w} R H M n

/-- Induction on cochains of degree `n + 1`, which are tensors of cochains of degree `n` and
elements of `H`. -/
private theorem cochains_succ_induction {M : Type (max v w)} [AddCommGroup M]
    [Module R M] {n : ℕ} {p : Cochains.{u, v, w} R H M (n + 1) → Prop}
    (add : ∀ c c', p c → p c' → p (c + c'))
    (tmul : ∀ (c : Cochains.{u, v, w} R H M n) (h : H), p (c ⊗ₜ[R] h)) (c) : p c :=
  TensorProduct.inductionOn c tmul add

/-- The module structure over `B` on the Hochschild cochains of `A`, through the factor `A`. The
cochains are defined by recursion on the degree, so the structure is also recursive. The scalar
tower in degree `n` is necessary for the module structure in degree `n + 1`; for this reason, one
definition gives both. -/
private def cochainsModule (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]
    (A : Type (max v w)) [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
    (B : Type x) [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] :
    (n : ℕ) → {_m : Module B (Cochains.{u, v, w} R H A n) //
      IsScalarTower R B (Cochains.{u, v, w} R H A n)}
  | 0 => ⟨inferInstanceAs (Module B A), inferInstanceAs (IsScalarTower R B A)⟩
  | n + 1 =>
    let _ := (cochainsModule R H A B n).val
    let _ := (cochainsModule R H A B n).property
    ⟨inferInstanceAs (Module B (Cochains.{u, v, w} R H A n ⊗[R] H)),
      inferInstanceAs (IsScalarTower R B (Cochains.{u, v, w} R H A n ⊗[R] H))⟩

private instance (n : ℕ) : Module B (Cochains.{u, v, w} R H A n) :=
  (cochainsModule R H A B n).val

private instance (n : ℕ) : IsScalarTower R B (Cochains.{u, v, w} R H A n) :=
  (cochainsModule R H A B n).property

private theorem smul_tmul_cochains (b : B) (n : ℕ) (c : Cochains.{u, v, w} R H A n) (h : H) :
    b • (c ⊗ₜ[R] h : Cochains.{u, v, w} R H A (n + 1)) = (b • c) ⊗ₜ[R] h :=
  -- The module structure in degree `n + 1` is the one of the left factor by definition.
  TensorProduct.smul_tmul' b c h

private theorem smul_cochains (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b : B) (n : ℕ)
    (c : Cochains.{u, v, w} R H A n) :
    b • c = cochainsMap.{u, v, w} (mulLeftHom (algebraMap B A b) (hB b)) n c := by
  induction n with
  | zero =>
    rw [cochainsMap_zero_apply, mulLeftHom_apply]
    -- In degree zero the recursive module structure reduces to the one on `A`.
    exact Algebra.smul_def (A := A) b c
  | succ n ih =>
    induction c using cochains_succ_induction with
    | add c c' h h' =>
      exact (smul_add b c c').trans ((congrArg₂ (· + ·) h h').trans (map_add _ c c').symm)
    | tmul c h =>
      refine (smul_tmul_cochains b n c h).trans ?_
      rw [ih, cochainsMap_succ_tmul]

/-- The Hochschild differential of `A` is linear over `B`. -/
private def differential (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ) :
    Cochains.{u, v, w} R H A n →ₗ[B] Cochains.{u, v, w} R H A (n + 1) where
  toFun := hochschildDifferential.{u, v, max v w} R H A n
  map_add' := map_add _
  map_smul' b c := by
    rw [smul_cochains hB, RingHom.id_apply]
    exact (LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap _ n) c).trans
      (smul_cochains hB b (n + 1) _).symm

section BaseChange

variable {B' : Type (max v w)} [CommRing B'] [Algebra R B'] [Algebra B B']
  [IsScalarTower R B B']

/-- The Hochschild cochains of `B' ⊗[B] A` are the base change of the Hochschild cochains of `A`. -/
private def cochainsEquiv :
    (n : ℕ) → B' ⊗[B] Cochains.{u, v, w} R H A n ≃ₗ[R] Cochains.{u, v, w} R H (B' ⊗[B] A) n
  | 0 => LinearEquiv.refl R (B' ⊗[B] A)
  | n + 1 => ((TensorProduct.AlgebraTensorModule.assoc R B B B'
      (Cochains.{u, v, w} R H A n) H).symm.restrictScalars R).trans
        (TensorProduct.congr (cochainsEquiv n) (LinearEquiv.refl R H))

private theorem cochainsEquiv_zero_tmul (a : B') (c : Cochains.{u, v, w} R H A 0) :
    cochainsEquiv (B := B) 0 (a ⊗ₜ c) = (TensorProduct.mk B B' A a c : B' ⊗[B] A) :=
  -- The cochains of degree zero are the coefficient module by definition.
  rfl

private theorem cochainsEquiv_succ_tmul (n : ℕ) (a : B')
    (c : Cochains.{u, v, w} R H A n) (h : H) :
    cochainsEquiv (B := B) (n + 1) (a ⊗ₜ (c ⊗ₜ[R] h : Cochains.{u, v, w} R H A (n + 1))) =
      cochainsEquiv n (a ⊗ₜ[B] c) ⊗ₜ[R] h :=
  -- `rw` does not identify the module structure in degree `n + 1` with the one of the left factor.
  (congrArg (TensorProduct.congr (cochainsEquiv n) (LinearEquiv.refl R H))
    (TensorProduct.AlgebraTensorModule.assoc_symm_tmul (R := R) (A := B) (B := B)
      (M := B') (P := Cochains.{u, v, w} R H A n) (Q := H) a c h)).trans
      (TensorProduct.congr_tmul _ _ _ _)

private theorem cochainsEquiv_tmul (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ)
    (a : B') (c : Cochains.{u, v, w} R H A n) :
    letI := baseChange B' hB
    cochainsEquiv n (a ⊗ₜ c) = cochainsMap.{u, v, w} (baseChangeMkHom hB a) n c := by
  let := baseChange B' hB
  induction n with
  | zero =>
    exact (cochainsEquiv_zero_tmul a c).trans <|
      (baseChangeMkHom_apply hB a c).symm.trans (cochainsMap_zero_apply _ _).symm
  | succ n ih =>
    induction c using cochains_succ_induction with
    | add c c' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h']
    | tmul c h => rw [cochainsEquiv_succ_tmul, ih, cochainsMap_succ_tmul]

private theorem cochainsEquiv_differential (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (n : ℕ) (t : B' ⊗[B] Cochains.{u, v, w} R H A n) :
    letI := baseChange B' hB
    cochainsEquiv (n + 1) ((differential hB n).lTensor B' t) =
      hochschildDifferential.{u, v, max v w} R H (B' ⊗[B] A) n (cochainsEquiv n t) := by
  let := baseChange B' hB
  induction t with
  | add t t' h h' =>
    rw [map_add, map_add, map_add, ← h, ← h']
    exact map_add (cochainsEquiv (n + 1)) _ _
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, cochainsEquiv_tmul hB]
    refine (cochainsEquiv_tmul hB (n + 1) a _).trans ?_
    exact (LinearMap.congr_fun
      (hochschildDifferential_comp_cochainsMap (baseChangeMkHom hB a) n) c).symm

private theorem exactAt_iff_exact_differential
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ) :
    (hochschildComplex.{u, v, max v w} R H A).ExactAt (n + 1) ↔
      Function.Exact (differential hB n) (differential hB (n + 1)) := by
  constructor
  · intro h c
    refine ⟨(exactAt_hochschildComplex_succ_iff R H A n).mp h c, ?_⟩
    rintro ⟨b, rfl⟩
    exact LinearMap.congr_fun
      (hochschildDifferential_comp_hochschildDifferential R H A n) b
  · intro h
    exact (exactAt_hochschildComplex_succ_iff R H A n).mpr fun z hz ↦ (h z).mp hz

private theorem exactAt_baseChange_iff_exact_lTensor (B' : Type (max v w)) [CommRing B']
    [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ) :
    letI := baseChange B' hB
    (hochschildComplex.{u, v, max v w} R H (B' ⊗[B] A)).ExactAt (n + 1) ↔
      Function.Exact ((differential hB n).lTensor B') ((differential hB (n + 1)).lTensor B') := by
  let := baseChange B' hB
  constructor
  · intro h t
    constructor
    · intro ht
      have hz : hochschildDifferential R H (B' ⊗[B] A) (n + 1) (cochainsEquiv (n + 1) t) = 0 :=
        (cochainsEquiv_differential hB (n + 1) t).symm.trans
          ((congrArg _ ht).trans (map_zero _))
      obtain ⟨w, hw⟩ := (exactAt_hochschildComplex_succ_iff R H (B' ⊗[B] A) n).mp
        h _ hz
      refine ⟨(cochainsEquiv n).symm w, (cochainsEquiv (n + 1)).injective ?_⟩
      refine (cochainsEquiv_differential hB n _).trans ?_
      rw [LinearEquiv.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩
      apply (cochainsEquiv (n + 2)).injective
      refine (cochainsEquiv_differential hB (n + 1) _).trans ?_
      rw [cochainsEquiv_differential hB n w]
      exact (LinearMap.congr_fun
        (hochschildDifferential_comp_hochschildDifferential R H (B' ⊗[B] A) n) _).trans
          (map_zero _).symm
  · intro ht
    apply (exactAt_hochschildComplex_succ_iff R H (B' ⊗[B] A) n).mpr
    intro z hz
    obtain ⟨c, rfl⟩ := (cochainsEquiv (B := B) (B' := B') (n + 1)).surjective z
    have hc : (differential hB (n + 1)).lTensor B' c = 0 := by
      apply (cochainsEquiv (B' := B') (n + 2)).injective
      -- The two module structures on cochains of degree `n + 2` agree by recursion.
      exact (cochainsEquiv_differential hB (n + 1) c).trans (hz.trans (map_zero _).symm)
    obtain ⟨b, rfl⟩ := (ht c).mp hc
    exact ⟨cochainsEquiv n b, (cochainsEquiv_differential hB n b).symm⟩

/-- Faithfully flat extension of the coinvariant algebra preserves and reflects exactness
of the Hochschild complex in every positive degree. -/
theorem exactAt_hochschildComplex_succ_baseChange_iff (B' : Type (max v w)) [CommRing B']
    [Algebra R B'] [Algebra B B'] [IsScalarTower R B B'] [Module.FaithfullyFlat B B']
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ) :
    letI := baseChange B' hB
    (hochschildComplex.{u, v, max v w} R H (B' ⊗[B] A)).ExactAt (n + 1) ↔
      (hochschildComplex.{u, v, max v w} R H A).ExactAt (n + 1) := by
  let := baseChange B' hB
  exact (exactAt_baseChange_iff_exact_lTensor B' hB n).trans
    ((Module.FaithfullyFlat.lTensor_exact_iff_exact B B' (differential hB n)
      (differential hB (n + 1))).trans (exactAt_iff_exact_differential hB n).symm)

end BaseChange

attribute [local instance] cofree

/-- If the Galois map is bijective, the Hochschild complexes of `A ⊗[B] A` and of the cofree
comodule `A ⊗[R] H` are isomorphic, so the first one is exact in positive degrees. -/
private theorem exactAt_baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    letI := baseChange A hB
    (hochschildComplex.{u, v, max v w} R H (A ⊗[B] A)).ExactAt (n + 1) := by
  let := baseChange A hB
  let f : Hom R H (A ⊗[B] A) (A ⊗[R] H) := galoisHom hB
  have hf : Function.Bijective f := by rwa [coe_galoisHom]
  let e : hochschildComplex.{u, v, max v w} R H (A ⊗[R] H) ≅
      hochschildComplex.{u, v, max v w} R H (A ⊗[B] A) :=
    { hom := cochainComplexMap (f.inverse hf)
      inv := cochainComplexMap f
      hom_inv_id := by rw [← cochainComplexMap_comp, Hom.comp_inverse, cochainComplexMap_id]
      inv_hom_id := by rw [← cochainComplexMap_comp, Hom.inverse_comp_self, cochainComplexMap_id] }
  exact (exactAt_hochschildComplex_cofree R H A n).of_iso e

/-- **The coordinate ring of a torsor is acyclic.** Let `A` be a comodule algebra over `H` that is
faithfully flat over an algebra `B` of coinvariants, with bijective Galois map. Then the Hochschild
complex of `A` is exact in positive degrees. -/
theorem exactAt_hochschildComplex_succ_of_bijective_galoisMap [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    (hochschildComplex.{u, v, max v w} R H A).ExactAt (n + 1) := by
  let := baseChange A hB
  exact (exactAt_hochschildComplex_succ_baseChange_iff A hB n).mp (exactAt_baseChange hB hg n)

/-- The Hochschild cohomology of the coordinate ring of a torsor vanishes in positive degrees. -/
theorem isZero_cohomology_succ_of_bijective_galoisMap [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    CategoryTheory.Limits.IsZero (cohomology.{u, v, w} R H A (n + 1)) :=
  (exactAt_hochschildComplex_succ_of_bijective_galoisMap hB hg n).isZero_homology

end

end TauCeti.ComoduleAlgebra
