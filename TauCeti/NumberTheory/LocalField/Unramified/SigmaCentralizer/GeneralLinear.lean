/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.GeneralLinear
public import TauCeti.Algebra.Category.FiniteIsocrystal.Matrix
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Basic

/-!
# The algebraic `σ`-centralizer for `GL_n`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius. A point `b ∈ GL_n(Breve E)` defines the isocrystal `D_b`, which is
`Breve E ^ n` with Frobenius `x ↦ b σ(x)`. The algebraic `σ`-centralizer `J_b`
(`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`) is the affine group over `E` of the matrices
`g` with `g b = b σ(g)`. We show that it is the affine group of units of the finite-dimensional
`E`-algebra `End D_b`, for every `b`. In particular `J_b(E)` is the automorphism group of `D_b`, and
`J_b` is smooth and geometrically connected of dimension `dim_E (End D_b)`.

The isocrystal is given here as a finite isocrystal `D` with a basis in which the matrix of the
Frobenius is `b`, so that the results apply to standard blocks and to direct sums. If `D` is simple
of slope `λ`, then `J_b` is the unit group of the division algebra `A_λ = End D`, and for a direct
sum of `m` copies of `D` it is `GL_m(A_λ)`. If `b` is diagonal and its entries have distinct
valuations, then `J_b` is a split torus of rank `n`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerIsoUnitGroup`: `J_b` is the unit group of
  `End D`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerRationalPointsMulEquiv`: `J_b(E) ≃* (End D)ˣ`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerIsoUnitGroupMatrix`: for `m` copies of `D`, it is
  the unit group of the algebra of `m × m` matrices over `End D`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerIsoSplitTorus`: for a diagonal matrix with
  entries of distinct valuations, it is the split torus.

## Main results

* `TauCeti.MaxUnramifiedCompletion.smooth_sigmaCentralizer_generalLinear`,
  `TauCeti.MaxUnramifiedCompletion.geometricallyConnected_sigmaCentralizer_generalLinear` and
  `TauCeti.MaxUnramifiedCompletion.ringKrullDim_sigmaCentralizer_generalLinear`: smoothness,
  geometric connectedness and the dimension.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  §§4.3–4.4.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Example III.4.4.
-/

public section

open CategoryTheory Module ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u v

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ}
  {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}
  {A : Type u} [CommRing A] [Algebra E A]

section Isocrystal

variable {D : FiniteIsocrystal.{v} (MaxUnramifiedCompletion.frobenius E)}
  (e : Basis (Fin n) (Breve E) D) (h : D.frobeniusMatrix e = GeneralLinear.pointsMulEquiv n b)
  {C : Type u} [Ring C] [Algebra E C] [Module.Finite E C] (f : C ≃ₐ[E] End D)

/-- **For `GL_n`, the algebraic `σ`-centralizer is the unit group of the endomorphism algebra of an
isocrystal.** Let `b ∈ GL_n(Breve E)` be the matrix of the Frobenius of an isocrystal `D` in a basis
`e`, for instance of the isocrystal `FiniteIsocrystal.ofMatrix` of `b` in the standard basis, and
let `f` identify an `E`-algebra `C` with `End D`. Then `J_b` is the affine group of units of `C`.
The isomorphism matches a unit of `C ⊗[E] A` with its matrix in the basis `e`
(`sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoUnitGroup_hom`).

The algebra `C` is always finite-dimensional, by `Matrix.finiteDimensional_twistedCommutant` and
`FiniteIsocrystal.endAlgEquivTwistedCommutant`. The instance is an argument because the affine group
of units is only defined for finite algebras. -/
noncomputable def sigmaCentralizerIsoUnitGroup :
    sigmaCentralizer b ≅ UnitGroup.coordinateHopfAlgebra E C :=
  CommHopfAlgCat.twistedCentralizerIsoUnitGroup _
    (f.trans (FiniteIsocrystal.endAlgEquivTwistedCommutant e h))

/-- Precomposition with `sigmaCentralizerIsoUnitGroup` sends a point of the unit group of `C` to the
point of `J_b` with the same matrix. -/
theorem sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoUnitGroup_hom
    (x : WithConv (UnitGroup.coordinateHopfAlgebra E C →ₐ[E] A)) :
    sigmaCentralizerPointsMulEquiv b A (toConv (x.ofConv.comp
      ((sigmaCentralizerIsoUnitGroup e h f).hom.hom :
        sigmaCentralizer b →ₐ[E] UnitGroup.coordinateHopfAlgebra E C))) =
      GeneralLinear.unitsTensorEquivTwistedCentralizer A
        (f.trans (FiniteIsocrystal.endAlgEquivTwistedCommutant e h))
        (UnitGroup.pointsMulEquiv E C A x) := by
  rw [sigmaCentralizerPointsMulEquiv_def]
  exact CommHopfAlgCat.twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_hom
    _ _ x

/-- Precomposition with the inverse of `sigmaCentralizerIsoUnitGroup` sends a point of `J_b` to the
point of the unit group of `C` with the same matrix. -/
theorem unitsTensorEquiv_pointsMulEquiv_comp_sigmaCentralizerIsoUnitGroup_inv
    (y : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    GeneralLinear.unitsTensorEquivTwistedCentralizer A
        (f.trans (FiniteIsocrystal.endAlgEquivTwistedCommutant e h))
        (UnitGroup.pointsMulEquiv E C A (toConv (y.ofConv.comp
          ((sigmaCentralizerIsoUnitGroup e h f).inv.hom :
            UnitGroup.coordinateHopfAlgebra E C →ₐ[E] sigmaCentralizer b)))) =
      sigmaCentralizerPointsMulEquiv b A y := by
  rw [sigmaCentralizerPointsMulEquiv_def]
  exact CommHopfAlgCat.unitsTensorEquiv_pointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_inv
    _ _ y

end Isocrystal

section RationalPoints

variable {D : FiniteIsocrystal.{v} (MaxUnramifiedCompletion.frobenius E)}
  (e : Basis (Fin n) (Breve E) D) (h : D.frobeniusMatrix e = GeneralLinear.pointsMulEquiv n b)

/-- **The group `J_b(E)` is the automorphism group of the isocrystal of `b`**, for
`b ∈ GL_n(Breve E)` the matrix of the Frobenius of `D` in a basis `e`. -/
noncomputable def sigmaCentralizerRationalPointsMulEquiv :
    WithConv (sigmaCentralizer b →ₐ[E] E) ≃* (End D)ˣ :=
  (sigmaCentralizerPointsMulEquiv b E).trans <|
    (GeneralLinear.unitsTensorEquivTwistedCentralizer E
      (FiniteIsocrystal.endAlgEquivTwistedCommutant e h)).symm.trans <|
        Units.mapEquiv (Algebra.TensorProduct.rid E E (End D)).toMulEquiv

/-- The matrix of a point `x` of `J_b(E)` is the matrix in the basis `e` of the corresponding
automorphism of `D`, read in `E ⊗[E] Breve E`. -/
theorem coe_pointsMulEquiv_sigmaCentralizerPointsMulEquiv_eq_map_toMatrix
    (x : WithConv (sigmaCentralizer b →ₐ[E] E)) :
    (GeneralLinear.pointsMulEquiv n (sigmaCentralizerPointsMulEquiv b E x :
        WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] E ⊗[E] Breve E)) :
          Matrix (Fin n) (Fin n) (E ⊗[E] Breve E)) =
      (LinearMap.toMatrix e e
        (sigmaCentralizerRationalPointsMulEquiv e h x : End D).asHom.hom).map
          (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] E ⊗[E] Breve E) := by
  obtain ⟨u, rfl⟩ := (sigmaCentralizerRationalPointsMulEquiv e h).symm.surjective x
  rw [MulEquiv.apply_symm_apply]
  simp only [sigmaCentralizerRationalPointsMulEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.apply_symm_apply]
  rw [GeneralLinear.coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer]
  ext i j
  simp

end RationalPoints

section Geometry

variable (b)

/-- For `GL_n`, the algebraic `σ`-centralizer of every point is smooth. -/
theorem smooth_sigmaCentralizer_generalLinear : Algebra.Smooth E (sigmaCentralizer b) :=
  CommHopfAlgCat.smooth_twistedCentralizer_generalLinear _ b

/-- For `GL_n`, the algebraic `σ`-centralizer of every point is geometrically connected. -/
theorem geometricallyConnected_sigmaCentralizer_generalLinear :
    geometricallyConnectedCommHopfAlgProperty E (sigmaCentralizer b) :=
  CommHopfAlgCat.geometricallyConnected_twistedCentralizer_generalLinear _ b

variable {b}

/-- For `GL_n`, the dimension of `J_b` is the dimension over `E` of the endomorphism algebra of the
isocrystal of `b`. -/
theorem ringKrullDim_sigmaCentralizer_generalLinear
    {D : FiniteIsocrystal.{v} (MaxUnramifiedCompletion.frobenius E)}
    (e : Basis (Fin n) (Breve E) D)
    (h : D.frobeniusMatrix e = GeneralLinear.pointsMulEquiv n b) :
    ringKrullDim (sigmaCentralizer b) = finrank E (End D) :=
  (CommHopfAlgCat.ringKrullDim_twistedCentralizer_generalLinear _ b).trans <| congrArg _
    (FiniteIsocrystal.endAlgEquivTwistedCommutant e h).toLinearEquiv.finrank_eq.symm

end Geometry

section Copies

variable {D : FiniteIsocrystal.{v} (MaxUnramifiedCompletion.frobenius E)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (e : Basis (Fin n) (Breve E) (FiniteIsocrystal.pi fun _ : ι ↦ D))
  (h : FiniteIsocrystal.frobeniusMatrix _ e = GeneralLinear.pointsMulEquiv n b)
  {C : Type u} [Ring C] [Algebra E C] [Module.Finite E C] (f : C ≃ₐ[E] End D)

/-- **Multiples of an isocrystal.** If `b ∈ GL_n(Breve E)` is the matrix of the Frobenius of the
direct sum of copies of an isocrystal `D` indexed by a finite type `ι`, and `f` identifies an
`E`-algebra `C` with `End D`, then `J_b` is the affine group of units of the algebra of `ι × ι`
matrices over `C`. For `m` copies this is `GL_m(C)`. If `D` is simple of slope `λ`, then `C = A_λ`
is a division algebra. -/
noncomputable def sigmaCentralizerIsoUnitGroupMatrix :
    sigmaCentralizer b ≅ UnitGroup.coordinateHopfAlgebra E (Matrix ι ι C) :=
  sigmaCentralizerIsoUnitGroup e h <| f.mapMatrix.trans
    ((FiniteIsocrystal.isBilimitBicone fun _ : ι ↦ D).endAlgEquivMatrix E).symm

/-- The isomorphism `sigmaCentralizerIsoUnitGroupMatrix` is `sigmaCentralizerIsoUnitGroup` for the
identification of `Matrix ι ι C` with the endomorphism algebra of the direct sum, in which a matrix
of endomorphisms of `D` acts on the copies of `D`. So the formulas for points in both directions
apply to it. -/
theorem sigmaCentralizerIsoUnitGroupMatrix_def :
    sigmaCentralizerIsoUnitGroupMatrix e h f = sigmaCentralizerIsoUnitGroup e h (f.mapMatrix.trans
      ((FiniteIsocrystal.isBilimitBicone fun _ : ι ↦ D).endAlgEquivMatrix E).symm) :=
  (rfl)

end Copies

section Diagonal

variable {d : Fin n → Breve E}
  (h : (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) (Breve E)) = Matrix.diagonal d)
  (hd : Function.Injective fun i ↦ valuation (Breve E) (d i))

include hd in
private theorem eq_zero_of_injective_valuation (i j : Fin n) (hij : i ≠ j) (x : Breve E)
    (hx : d i * MaxUnramifiedCompletion.frobenius E x = d j * x) : x = 0 := by
  by_contra hx0
  refine hij (hd ?_)
  have := congrArg (valuation (Breve E)) hx
  rw [map_mul, map_mul, frobenius_valuation_eq] at this
  exact mul_right_cancel₀ ((map_ne_zero _).2 hx0) this

/-- **Distinct slopes.** If `b ∈ GL_n(Breve E)` is a diagonal matrix whose entries have pairwise
distinct valuations, then `J_b` is the split torus of rank `n`, embedded as the diagonal matrices
(`coe_sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoSplitTorus_hom`). For example, for
`n = 2` and `b = diagonal (1, ϖ)`, with slopes `0` and `1`, it is `𝔾ₘ × 𝔾ₘ`. -/
noncomputable def sigmaCentralizerIsoSplitTorus :
    sigmaCentralizer b ≅
      (DiagonalizableGroup.coordinateRing E (SplitTorus.characterGroup (Fin n))).obj :=
  CommHopfAlgCat.twistedCentralizerIsoSplitTorus _ h (eq_zero_of_injective_valuation hd)

/-- Precomposition with `sigmaCentralizerIsoSplitTorus` sends the point of the split torus with
coordinates `c i ∈ Aˣ` to the point of `J_b` with matrix `diagonal (c i ⊗ 1)`. -/
theorem coe_sigmaCentralizerPointsMulEquiv_comp_sigmaCentralizerIsoSplitTorus_hom
    (x : WithConv (MonoidAlgebra E (Multiplicative (Fin n →₀ ℤ)) →ₐ[E] A)) :
    (GeneralLinear.pointsMulEquiv n (sigmaCentralizerPointsMulEquiv b A (toConv (x.ofConv.comp
      ((sigmaCentralizerIsoSplitTorus h hd).hom.hom :
        sigmaCentralizer b →ₐ[E] MonoidAlgebra E (Multiplicative (Fin n →₀ ℤ))))) :
          WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] A ⊗[E] Breve E)) :
            Matrix (Fin n) (Fin n) (A ⊗[E] Breve E)) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv x i : A) ⊗ₜ 1 := by
  rw [sigmaCentralizerPointsMulEquiv_def]
  exact CommHopfAlgCat.coe_twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoSplitTorus_hom
    _ h (eq_zero_of_injective_valuation hd) x

/-- Precomposition with the inverse of `sigmaCentralizerIsoSplitTorus` sends a point `y` of `J_b` to
the point of the split torus whose coordinates `c i ∈ Aˣ` are the diagonal entries of the matrix of
`y`: this matrix is `diagonal (c i ⊗ 1)`. -/
theorem coe_sigmaCentralizerPointsMulEquiv_eq_diagonal
    (y : WithConv (sigmaCentralizer b →ₐ[E] A)) :
    (GeneralLinear.pointsMulEquiv n (sigmaCentralizerPointsMulEquiv b A y :
      WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] A ⊗[E] Breve E)) :
        Matrix (Fin n) (Fin n) (A ⊗[E] Breve E)) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv (toConv (y.ofConv.comp
        ((sigmaCentralizerIsoSplitTorus h hd).inv.hom :
          MonoidAlgebra E (Multiplicative (Fin n →₀ ℤ)) →ₐ[E] sigmaCentralizer b))) i : A)
            ⊗ₜ 1 := by
  rw [sigmaCentralizerPointsMulEquiv_def]
  exact CommHopfAlgCat.coe_twistedCentralizerPointsMulEquiv_eq_diagonal
    _ h (eq_zero_of_injective_valuation hd) y

end Diagonal

end TauCeti.MaxUnramifiedCompletion
