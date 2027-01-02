/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Point
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Algebra
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect

/-!
# The forms on a point and the constant functions

Let `M` be a manifold with an almost complex structure for which `d = ∂ + ∂bar`, such as a complex
manifold. The constant functions and the value at a point `m` of `M` are morphisms of Dolbeault
complexes `ℂ → A(M) → ℂ` whose composite is the identity, where `ℂ` is the algebra
`TauCeti.Hodge.pointDolbeaultAlgebra` in type `(0, 0)` and the first morphism is
`TauCeti.Hodge.DolbeaultAlgebra.algebraMapHom`. Both are multiplicative. So the Deligne cohomology
of a point is a direct summand of that of `M`.

On a manifold of dimension zero every differential form of positive degree vanishes. Its Dolbeault
algebra is therefore concentrated in type `(0, 0)`
(`TauCeti.SmoothAlmostComplexStructure.typePiece_eq_bot_of_subsingleton`), and its Deligne
cohomology is computed by the results of
`TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.TypeZero`. If the manifold is a single point, the
two morphisms are inverse to each other, and its Deligne complexes are those of
`TauCeti.Hodge.pointDolbeaultAlgebra`. This justifies the name of that algebra.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom`: the value at a point, as a morphism of
  Dolbeault complexes.
* `TauCeti.SmoothAlmostComplexStructure.pointDeligneComplexIso`: the Deligne complexes of
  `TauCeti.Hodge.pointDolbeaultAlgebra` are those of a manifold which is a single point.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom_mul` and
  `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom_one`: the value at a point is
  multiplicative and unital.
* `TauCeti.SmoothAlmostComplexStructure.evalDolbeaultHom_comp_algebraMapHom`: the value at a point
  of a constant function is the constant.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold DirectSum

namespace TauCeti

open Hodge InternalGrading

namespace SmoothAlmostComplexStructure

open SmoothForm

section Hom

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M}
  (hd : ∀ (k : ℕ) (φ : SmoothForm I M ℂ k), mextDerivₗ I k φ = J.del φ + J.delBar φ)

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
    simp
  map_delBar' x := by
    simp

/-- The value at `m` of a form is the value at `m` of its component of degree `0`. -/
@[simp]
theorem evalDolbeaultHom_apply (m : M) (x : ⨁ k, SmoothForm I M ℂ k) :
    evalDolbeaultHom hd m x = (x 0).val m 0 :=
  (rfl)

/-- The value at a point is multiplicative. It therefore induces ring homomorphisms on Deligne
cohomology, by `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`. -/
theorem evalDolbeaultHom_mul (m : M) (x y : ⨁ k, SmoothForm I M ℂ k) :
    evalDolbeaultHom hd m (x * y) = evalDolbeaultHom hd m x * evalDolbeaultHom hd m y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | of k φ =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | of l ψ =>
      simp only [evalDolbeaultHom_apply, of_mul_of]
      rcases eq_or_ne k 0 with rfl | hk
      · rcases eq_or_ne l 0 with rfl | hl
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hl.symm,
            DirectSum.of_eq_of_ne (0 + l) 0 _ (by omega)]
      · simp [DirectSum.of_eq_of_ne _ _ _ hk.symm, DirectSum.of_eq_of_ne (k + l) 0 _ (by omega)]

/-- The value at a point of the constant function `1` is `1`. -/
theorem evalDolbeaultHom_one (m : M) : evalDolbeaultHom hd m 1 = 1 := by
  simp [DirectSum.one_def, RoughForm.ofFunction_apply, ContMDiffMap.const_apply]

/-- The value at a point of a constant function is the constant. -/
@[simp]
theorem evalDolbeaultHom_comp_algebraMapHom (m : M) :
    (evalDolbeaultHom hd m).comp (J.dolbeaultAlgebra hd).algebraMapHom = .id _ :=
  DolbeaultComplex.Hom.ext fun z ↦ by
    simp [DirectSum.algebraMap_apply, gAlgebra_toFun, ContMDiffMap.const_apply]

/-! ### One-point manifolds -/

/-- On a manifold which is a single point, every form is the constant function with its value. -/
@[simp]
theorem algebraMapHom_comp_evalDolbeaultHom [Subsingleton M] (m : M) :
    (J.dolbeaultAlgebra hd).algebraMapHom.comp (evalDolbeaultHom hd m) = .id _ := by
  have : Nonempty M := ⟨m⟩
  -- A manifold of positive dimension is empty or infinite.
  have : Subsingleton E := not_nontrivial_iff_subsingleton.1 fun _ ↦
    not_finite_iff_infinite.2 (I.infinite_of_nontrivial (M := M)) inferInstance
  exact DolbeaultComplex.Hom.ext fun x ↦ DFinsupp.ext fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · ext y v
      obtain rfl := Subsingleton.elim m y
      obtain rfl := Subsingleton.elim 0 v
      simp [DirectSum.algebraMap_apply, gAlgebra_toFun, ContMDiffMap.const_apply]
    · have h₀ (φ : SmoothForm I M ℂ k) : φ = 0 := φ.eq_zero_of_finrank_lt <| by
        rw [Module.finrank_zero_of_subsingleton]; exact Nat.pos_of_ne_zero hk
      exact (h₀ _).trans (h₀ _).symm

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
  hom := DolbeaultComplex.deligneMap (J.dolbeaultAlgebra hd).algebraMapHom p
  inv := DolbeaultComplex.deligneMap (evalDolbeaultHom hd default) p
  hom_inv_id := by
    rw [← DolbeaultComplex.deligneMap_comp, evalDolbeaultHom_comp_algebraMapHom,
      DolbeaultComplex.deligneMap_id]
  inv_hom_id := by
    rw [← DolbeaultComplex.deligneMap_comp, algebraMapHom_comp_evalDolbeaultHom,
      DolbeaultComplex.deligneMap_id]

/-- The isomorphism of Deligne complexes is induced by the inclusion of the constants. -/
@[simp]
theorem pointDeligneComplexIso_hom :
    (pointDeligneComplexIso hd p).hom =
      DolbeaultComplex.deligneMap (J.dolbeaultAlgebra hd).algebraMapHom p :=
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
