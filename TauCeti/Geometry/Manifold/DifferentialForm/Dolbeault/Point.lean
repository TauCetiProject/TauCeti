/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Point
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect

/-!
# The forms on a point and the constant functions

Let `M` be a manifold with an almost complex structure for which `d = ∂ + ∂bar`, such as a complex
manifold. The constant functions and the value at a point `m` of `M` are morphisms of Dolbeault
complexes `ℂ → A(M) → ℂ` whose composite is the identity, where `ℂ` is the algebra
`TauCeti.Hodge.pointDolbeaultAlgebra` in type `(0, 0)`. So the Deligne cohomology of a point is a
direct summand of that of `M`.

On a manifold of dimension zero every differential form of positive degree vanishes. Its Dolbeault
algebra is therefore concentrated in type `(0, 0)`, and its Deligne cohomology is computed by the
results of `TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.TypeZero`. If the manifold is a single
point, the two morphisms are inverse to each other, and its Deligne complexes are those of
`TauCeti.Hodge.pointDolbeaultAlgebra`. This justifies the name of that algebra.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.constDolbeaultHom`: the inclusion of the constants in the
  forms, as a morphism of Dolbeault complexes.
* `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom`: the value at a point, as a morphism of
  Dolbeault complexes.
* `TauCeti.SmoothAlmostComplexStructure.pointDeligneComplexIso`: the Deligne complexes of
  `TauCeti.Hodge.pointDolbeaultAlgebra` are those of a manifold which is a single point.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom_comp_constDolbeaultHom`: the value at a
  point of a constant function is the constant.
* `TauCeti.SmoothAlmostComplexStructure.typePiece_eq_bot_of_subsingleton`: the forms on a
  manifold of dimension zero have type `(0, 0)`.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold DirectSum

namespace TauCeti

open Hodge

namespace SmoothAlmostComplexStructure

open SmoothForm

section Hom

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M}
  (hd : ∀ (k : ℕ) (φ : SmoothForm I M ℂ k), mextDerivₗ I k φ = J.del φ + J.delBar φ)

private theorem dolbeaultAlgebra_del_one : (J.dolbeaultAlgebra hd).del 1 = 0 := by
  have h := (J.dolbeaultAlgebra hd).del_mul (r := 0) (s := 0) SetLike.GradedOne.one_mem 1
  simpa using h

private theorem dolbeaultAlgebra_delBar_one : (J.dolbeaultAlgebra hd).delBar 1 = 0 := by
  have h := J.dolbeaultAlgebra_d_one hd
  rwa [DolbeaultComplex.d_apply, dolbeaultAlgebra_del_one, zero_add] at h

private theorem dolbeaultAlgebra_del_apply_zero (x : ⨁ k, SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).del x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k φ => rw [dolbeaultAlgebra_del_of, DirectSum.of_eq_of_ne _ _ _ k.succ_ne_zero.symm]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

private theorem dolbeaultAlgebra_delBar_apply_zero (x : ⨁ k, SmoothForm I M ℂ k) :
    (J.dolbeaultAlgebra hd).delBar x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k φ => rw [dolbeaultAlgebra_delBar_of, DirectSum.of_eq_of_ne _ _ _ k.succ_ne_zero.symm]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

/-- The inclusion of the constant functions in the forms on `M`, as a morphism of Dolbeault
complexes from the Dolbeault algebra of a point. -/
def constDolbeaultHom : DolbeaultComplex.Hom pointDolbeaultAlgebra.toDolbeaultComplex
    (J.dolbeaultAlgebra hd).toDolbeaultComplex where
  toLinearMap := Algebra.linearMap ℂ _
  map_mem' {i z} hz := by
    obtain rfl | rfl := mem_typeZero_iff.1 hz
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
    · simp
  map_conj' z := by
    simp [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smulₛₗ]
  map_del' z := by
    simp [DolbeaultComplex.del_eq_zero_of_concentrated _ fun _ ↦ typeZero_eq_bot ℂ,
      Algebra.algebraMap_eq_smul_one, dolbeaultAlgebra_del_one]
  map_delBar' z := by
    simp [DolbeaultComplex.delBar_eq_zero_of_concentrated _ fun _ ↦ typeZero_eq_bot ℂ,
      Algebra.algebraMap_eq_smul_one, dolbeaultAlgebra_delBar_one]

/-- The morphism of the constants sends `z` to the constant function `z`. -/
@[simp]
theorem constDolbeaultHom_apply (z : ℂ) :
    constDolbeaultHom hd z = algebraMap ℂ (⨁ k, SmoothForm I M ℂ k) z :=
  (rfl)

/-- The value at a point `m` of `M` of the component of degree `0` of a form, as a morphism of
Dolbeault complexes to the Dolbeault algebra of a point. -/
def evalDolbeaultHom (m : M) : DolbeaultComplex.Hom (J.dolbeaultAlgebra hd).toDolbeaultComplex
    pointDolbeaultAlgebra.toDolbeaultComplex where
  toLinearMap :=
    { toFun x := (x 0).val m 0
      map_add' x y := by simp
      map_smul' c x := by rw [DirectSum.smul_apply]; simp }
  map_mem' {i x} hx := by
    obtain rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩ := J.mem_typePiece_iff.1 hx
    · simp
    · rcases eq_or_ne k 0 with rfl | hk
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hφ.add_eq
        simp
      · simp [DirectSum.of_eq_of_ne _ _ _ hk.symm]
  map_conj' x := by
    simp
  map_del' x := by
    simp [DolbeaultComplex.del_eq_zero_of_concentrated _ fun _ ↦ typeZero_eq_bot ℂ,
      dolbeaultAlgebra_del_apply_zero]
  map_delBar' x := by
    simp [DolbeaultComplex.delBar_eq_zero_of_concentrated _ fun _ ↦ typeZero_eq_bot ℂ,
      dolbeaultAlgebra_delBar_apply_zero]

/-- The value at `m` of a form is the value at `m` of its component of degree `0`. -/
@[simp]
theorem evalDolbeaultHom_apply (m : M) (x : ⨁ k, SmoothForm I M ℂ k) :
    evalDolbeaultHom hd m x = (x 0).val m 0 :=
  (rfl)

omit [IsManifold I ∞ M] in
private theorem contMDiffMap_const_apply (z : ℂ) (m : M) :
    (ContMDiffMap.const z : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) m = z :=
  rfl

/-- The value at a point of a constant function is the constant. -/
@[simp]
theorem evalDolbeaultHom_comp_constDolbeaultHom (m : M) :
    (evalDolbeaultHom hd m).comp (constDolbeaultHom hd) = .id _ :=
  DolbeaultComplex.Hom.ext fun z ↦ by
    simp [DirectSum.algebraMap_apply, gAlgebra_toFun, contMDiffMap_const_apply]

/-! ### Dimension zero -/

variable [Subsingleton E]

private theorem eq_zero_of_ne_zero {k : ℕ} (hk : k ≠ 0) (φ : SmoothForm I M ℂ k) : φ = 0 :=
  φ.eq_zero_of_finrank_lt (by rw [Module.finrank_zero_of_subsingleton]; exact Nat.pos_of_ne_zero hk)

variable (J) in
/-- On a manifold of dimension zero there are no nonzero forms of type other than `(0, 0)`. -/
theorem typePiece_eq_bot_of_subsingleton {i : ℤ × ℤ} (hi : i ≠ 0) : J.typePiece i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩ := J.mem_typePiece_iff.1 hx
  · rfl
  · have hk : k ≠ 0 := by
      have := hφ.add_eq
      simp only [ne_eq, Prod.mk_eq_zero] at hi
      omega
    rw [eq_zero_of_ne_zero hk φ, map_zero]

omit [Subsingleton E] in
/-- On a manifold which is a single point, every form is the constant function with its value. -/
@[simp]
theorem constDolbeaultHom_comp_evalDolbeaultHom [Subsingleton M] (m : M) :
    (constDolbeaultHom hd).comp (evalDolbeaultHom hd m) = .id _ := by
  have : Nonempty M := ⟨m⟩
  -- A manifold of positive dimension is empty or infinite.
  have : Subsingleton E := not_nontrivial_iff_subsingleton.1 fun _ ↦
    not_finite_iff_infinite.2 (I.infinite_of_nontrivial (M := M)) inferInstance
  exact DolbeaultComplex.Hom.ext fun x ↦ DFinsupp.ext fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · ext y v
      obtain rfl := Subsingleton.elim m y
      obtain rfl := Subsingleton.elim 0 v
      simp [DirectSum.algebraMap_apply, gAlgebra_toFun, contMDiffMap_const_apply]
    · exact (eq_zero_of_ne_zero hk _).trans (eq_zero_of_ne_zero hk _).symm

end Hom

section Iso

variable {E M : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Unique M] {J : SmoothAlmostComplexStructure I M}
  (hd : ∀ (k : ℕ) (φ : SmoothForm I M ℂ k), mextDerivₗ I k φ = J.del φ + J.delBar φ) (p : ℤ)

/-- The Deligne complexes of `TauCeti.Hodge.pointDolbeaultAlgebra` are isomorphic to those of the
forms on a manifold which is a single point, by the inclusion of the constants. -/
def pointDeligneComplexIso :
    pointDolbeaultAlgebra.deligneComplex p ≅ (J.dolbeaultAlgebra hd).deligneComplex p where
  hom := DolbeaultComplex.deligneMap (constDolbeaultHom hd) p
  inv := DolbeaultComplex.deligneMap (evalDolbeaultHom hd default) p
  hom_inv_id := by
    rw [← DolbeaultComplex.deligneMap_comp, evalDolbeaultHom_comp_constDolbeaultHom,
      DolbeaultComplex.deligneMap_id]
  inv_hom_id := by
    rw [← DolbeaultComplex.deligneMap_comp, constDolbeaultHom_comp_evalDolbeaultHom,
      DolbeaultComplex.deligneMap_id]

/-- The isomorphism of Deligne complexes is induced by the inclusion of the constants. -/
@[simp]
theorem pointDeligneComplexIso_hom :
    (pointDeligneComplexIso hd p).hom =
      DolbeaultComplex.deligneMap (constDolbeaultHom hd) p :=
  (rfl)

/-- The inverse isomorphism of Deligne complexes is induced by the value at the point. -/
@[simp]
theorem pointDeligneComplexIso_inv :
    (pointDeligneComplexIso hd p).inv =
      DolbeaultComplex.deligneMap (evalDolbeaultHom hd default) p :=
  (rfl)

end Iso

end SmoothAlmostComplexStructure

end TauCeti
