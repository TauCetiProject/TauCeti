/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Unit

/-!
# Integer tensor powers of the twisting sheaf `𝒪(1)` of a relative `Proj`

Let `A` be a graded algebra on a scheme `X` with quasi-coherent homogeneous components, and suppose
that the standard opens `D₊(f)` of the elements `f` of degree one cover every chart of the relative
`Proj` of `A`, for instance because `A` is generated in degree one. Then the twisting sheaves
`𝒪(n)` are line bundles, and this file constructs isomorphisms `𝒪(1)^{⊗ n} ≅ 𝒪(n)` for every
`n ∈ ℤ`. They are determined by `𝒪 ≅ 𝒪(0)` and by multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(1 + n)`.

This extends the construction of `AlgebraicGeometry.Proj.tensorPowTwistingSheafIso` from
absolute `Proj` to relative `Proj` and from natural to integer powers. The multiplication in
`TwistingSheaf.TensorProduct` follows `AlgebraicGeometry.Proj.twistingSheaf.tensorObjIso`.

## Main results

* `relativeProjTensorZPowTwistingSheafIso A h n`: the isomorphism `𝒪(1)^{⊗ n} ≅ 𝒪(n)`.
* `tensorZPowSuccIso_trans_relativeProjTensorZPowTwistingSheafIso`: the isomorphisms
  `𝒪(1)^{⊗ n} ≅ 𝒪(n)` are compatible with multiplication by `𝒪(1)`.

## References

* [The Stacks Project, Lemma 27.16.11](https://stacks.math.columbia.edu/tag/01O4)
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.CommMon

open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
  (h : ∀ U : X.Opens, IsAffineOpen U →
    ⨆ f : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) f = ⊤)

/-- **`𝒪(1)^{⊗ n} ≅ 𝒪(n)` on a relative `Proj`, for every `n ∈ ℤ`.** The isomorphism at `n = 0` is
`𝒪 ≅ 𝒪(0)`, and multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(1 + n)` relates the isomorphisms at `n` and
`n + 1`. For negative `n`, the source is a tensor power of the dual of `𝒪(1)`. -/
def relativeProjTensorZPowTwistingSheafIso (n : ℤ) :
    (A.relativeProjTwistingLineBundle h 1).tensorZPow n ≅ A.relativeProjTwistingLineBundle h n :=
  InvertibleSheaf.tensorZPowIsoOfSucc A.relativeProjTensorUnitIsoTwistingSheafZero (fun n ↦
    A.relativeProjTwistingSheafTensorObjIso h 1 n ≪≫
      eqToIso (congrArg (A.relativeProjTwistingLineBundle h) (add_comm 1 n))) n

/-- `𝒪(1)^{⊗ 0} ≅ 𝒪(0)` is the identification of the monoidal unit with `𝒪(0)`. -/
@[simp]
theorem relativeProjTensorZPowTwistingSheafIso_zero :
    A.relativeProjTensorZPowTwistingSheafIso h 0 =
      A.relativeProjTensorUnitIsoTwistingSheafZero :=
  InvertibleSheaf.tensorZPowIsoOfSucc_zero _ _

/-- The isomorphisms `𝒪(1)^{⊗ n} ≅ 𝒪(n)` turn the multiplication by `𝒪(1)` of tensor powers into
the multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(1 + n)`, for every `n ∈ ℤ`. -/
theorem tensorZPowSuccIso_trans_relativeProjTensorZPowTwistingSheafIso (n : ℤ) :
    (A.relativeProjTwistingLineBundle h 1).tensorZPowSuccIso n ≪≫
        A.relativeProjTensorZPowTwistingSheafIso h (n + 1) =
      whiskerLeftIso _ (A.relativeProjTensorZPowTwistingSheafIso h n) ≪≫
        A.relativeProjTwistingSheafTensorObjIso h 1 n ≪≫
          eqToIso (congrArg (A.relativeProjTwistingLineBundle h) (add_comm 1 n)) :=
  InvertibleSheaf.tensorZPowSuccIso_trans_tensorZPowIsoOfSucc _ _ n

/-- `𝒪(1)^{⊗ 1} ≅ 𝒪(1)` is the right unitor of `𝒪(1)`. -/
@[simp]
theorem relativeProjTensorZPowTwistingSheafIso_one :
    A.relativeProjTensorZPowTwistingSheafIso h 1 =
      ρ_ (A.relativeProjTwistingLineBundle h 1) := by
  refine (InvertibleSheaf.tensorZPowIsoOfSucc_one _ _).trans (Iso.ext ?_)
  exact relativeProjTwistingSheafTensorObjIso_right_unitality A h 1

end CategoryTheory.CommMon
