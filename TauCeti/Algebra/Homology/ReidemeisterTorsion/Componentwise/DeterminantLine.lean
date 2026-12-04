/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.DeterminantLine

/-!
# The determinant readout of the field components of a based two-periodic complex

Let `C` be a two-periodic complex of modules over a commutative ring `A`, with ordered bases
`c i : Basis (Fin (n i)) A (C.X i)`, and `φ : A →+* K` a ring homomorphism into a field. The
coordinate base change `HomologicalComplex.matrixBaseChange c φ` is a two-periodic complex of
finite-dimensional `K`-vector spaces `Kⁿ⁽ⁱ⁾`, so it has a determinant readout
`det Kⁿ⁽⁰⁾ ⊗ (det Kⁿ⁽¹⁾)^* ≃ det H₀ ⊗ (det H₁)^*`
(`HomologicalComplex.parityDetLineEquiv`), defined whether or not the base change is acyclic.
When `φ` is the map `A → Q → Q ⧸ m` to a field component of a reduced Artinian ring `Q`, such as
the total ring of fractions of a Novikov ring, this is the determinant-line refinement of the
component of the componentwise torsion `HomologicalComplex.componentwiseParityTorsion c f` in
`Q ⧸ m`. On an acyclic component the readout of the standard bases is that component times the
standard generator of the trivial homology lines
(`HomologicalComplex.parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul`).
On a component that is not acyclic the component of the torsion is `0`
(`HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff`), while the readout is still an
isomorphism onto the determinant lines of the nonzero homology.

Changing the bases `c` of `C` to `c'` changes the coordinate base change, but the two are
isomorphic through the coordinate base change of the identity of `C`
(`HomologicalComplex.matrixBaseChangeMapIso`), whose components are the images under `φ` of the
matrices of `c' i` in `c i`. By the naturality of the readout
(`HomologicalComplex.parityDetLineEquiv_congr`), the readout of the standard bases for `c'`,
carried to the homology of the base change for `c` by this isomorphism, is
`φ [c'₀ / c₀] · φ [c₁ / c'₁]` times the readout of the standard bases for `c`, where `[c'ᵢ / cᵢ]`
is the determinant of `c' i` with respect to `c i`
(`HomologicalComplex.parityDetLineEquiv_matrixBaseChange_eq_mul_det`). On an acyclic base change
this is the basis-change formula for the torsion of a coordinate base change
(`HomologicalComplex.parityTorsion_matrixBaseChange_eq_mul_det`); the formula for the readout also
holds on the components that are not acyclic, where the torsion is `0` and records nothing.

## Main results

* `HomologicalComplex.parityDetLineEquiv_matrixBaseChange_eq_mul_det`: the basis-change formula for
  the determinant readout of a coordinate base change.
* `HomologicalComplex.parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul`:
  on an acyclic field component the readout of the standard bases is the component of the
  componentwise torsion.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.3 (torsions over finite
  products of fields).
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2 (torsion of two-periodic complexes).
-/

public section

open CategoryTheory Module TauCeti

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ}

section BasisChange

variable {K : Type*} [Field K] (φ : A →+* K) (c c' : ∀ i, Basis (Fin (n i)) A (C.X i))

/-- The matrix of the coordinate base change of the identity of `C`, from the bases `c'` to the
bases `c`, is the image under `φ` of the matrix of `c' i` in `c i`. -/
private theorem toMatrix_matrixBaseChangeMap_id (i : ZMod 2) :
    LinearMap.toMatrix (C.matrixBaseChangeBasis c' φ i) (C.matrixBaseChangeBasis c φ i)
        ((matrixBaseChangeMap c φ c' (𝟙 C)).f i).hom =
      ((c i).toMatrix (c' i)).map φ := by
  rw [toMatrix_matrixBaseChangeMap_f, id_f, ModuleCat.hom_id,
    LinearMap.toMatrix_id_eq_basis_toMatrix]

/-- The determinant of the coordinate base change of the identity of `C`, from the bases `c'` to
the bases `c`, is the image under `φ` of the determinant of `c' i` with respect to `c i`. -/
private theorem det_toMatrix_matrixBaseChangeMap_id (i : ZMod 2) :
    (LinearMap.toMatrix (C.matrixBaseChangeBasis c' φ i) (C.matrixBaseChangeBasis c φ i)
        ((matrixBaseChangeMap c φ c' (𝟙 C)).f i).hom).det =
      φ ((c i).det (c' i)) := by
  rw [toMatrix_matrixBaseChangeMap_id, Basis.det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

/-- **The basis-change formula for the determinant readout of a coordinate base change.** Let
`ω₀`, `ω₁` be the exterior products of the standard bases of the coordinate base change of `C`
along `φ : A →+* K` for the bases `c`, `ξ₁` the functional on its odd determinant line with
`ξ₁ ω₁ = 1`, and `ω₀'`, `ω₁'`, `ξ₁'` the same for the bases `c'`. The isomorphism of the two
coordinate base changes given by the coordinate base change of the identity of `C` carries the
readout of `ω₀' ⊗ ξ₁'` to `φ [c'₀ / c₀] · φ [c₁ / c'₁]` times the readout of `ω₀ ⊗ ξ₁`, where
`[c'ᵢ / cᵢ]` is the determinant of `c' i` with respect to `c i`. This holds whether or not the
base changes are acyclic. -/
theorem parityDetLineEquiv_matrixBaseChange_eq_mul_det
    {ω₀ : detLine K ((C.matrixBaseChange c φ).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 0) (C.matrixBaseChangeBasis c φ 0))
    {ω₁ : detLine K ((C.matrixBaseChange c φ).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 1) (C.matrixBaseChangeBasis c φ 1))
    {ξ₁ : Dual K (detLine K ((C.matrixBaseChange c φ).X 1))} (hξ₁ : ξ₁ ω₁ = 1)
    {ω₀' : detLine K ((C.matrixBaseChange c' φ).X 0)}
    (hω₀' : (ω₀' : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 0) (C.matrixBaseChangeBasis c' φ 0))
    {ω₁' : detLine K ((C.matrixBaseChange c' φ).X 1)}
    (hω₁' : (ω₁' : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 1) (C.matrixBaseChangeBasis c' φ 1))
    {ξ₁' : Dual K (detLine K ((C.matrixBaseChange c' φ).X 1))} (hξ₁' : ξ₁' ω₁' = 1) :
    TensorProduct.congr
        (homologyMapIso (matrixBaseChangeMapIso c φ c' (Iso.refl C)) 0).toLinearEquiv.detLineCongr
        (homologyMapIso (matrixBaseChangeMapIso c φ c' (Iso.refl C))
          1).toLinearEquiv.detLineCongr.symm.dualMap
        ((C.matrixBaseChange c' φ).parityDetLineEquiv (ω₀' ⊗ₜ ξ₁')) =
      (φ ((c 0).det (c' 0)) * φ ((c' 1).det (c 1))) •
        (C.matrixBaseChange c φ).parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) := by
  set E := matrixBaseChangeMapIso c φ c' (Iso.refl C)
  have hE₀ : ((Hom.isoApp E 0).toLinearEquiv : _ →ₗ[K] _) =
      ((matrixBaseChangeMap c φ c' (𝟙 C)).f 0).hom := by
    simp [E]
  have hE₁ : ((Hom.isoApp E 1).toLinearEquiv.symm : _ →ₗ[K] _) =
      ((matrixBaseChangeMap c' φ c (𝟙 C)).f 1).hom := by
    simp [E]
  -- The isomorphism `E` multiplies `ω₀'` by `φ [c'₀ / c₀]`.
  have h₀ : (Hom.isoApp E 0).toLinearEquiv.detLineCongr ω₀' = φ ((c 0).det (c' 0)) • ω₀ := by
    rw [LinearEquiv.detLineCongr_eq_det_toMatrix_smul _ _ _ hω₀' hω₀, hE₀]
    exact congrArg (· • ω₀) (det_toMatrix_matrixBaseChangeMap_id φ c c' 0)
  -- Its inverse multiplies `ω₁` by `φ [c₁ / c'₁]`, so its transpose multiplies `ξ₁'` by the same.
  have h₁ : (Hom.isoApp E 1).toLinearEquiv.detLineCongr.symm.dualMap ξ₁' =
      φ ((c' 1).det (c 1)) • ξ₁ := by
    have hω : (Hom.isoApp E 1).toLinearEquiv.detLineCongr.symm ω₁ =
        φ ((c' 1).det (c 1)) • ω₁' := by
      rw [LinearEquiv.detLineCongr_symm, LinearEquiv.detLineCongr_eq_det_toMatrix_smul _ _ _ hω₁
        hω₁', hE₁]
      exact congrArg (· • ω₁') (det_toMatrix_matrixBaseChangeMap_id φ c' c 1)
    have hne : ω₁ ≠ 0 := by
      rintro rfl
      simp at hξ₁
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' ω₁ hne).1 (finrank_detLine K _) y
    simp only [map_smul, LinearMap.smul_apply, LinearEquiv.dualMap_apply, hω, hξ₁, hξ₁',
      smul_eq_mul, mul_comm]
  rw [← parityDetLineEquiv_congr, TensorProduct.congr_tmul, h₀, h₁, TensorProduct.smul_tmul_smul,
    map_smul]

end BasisChange

section Componentwise

variable {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {f : A →+* Q}

/-- **On an acyclic field component the determinant readout is the componentwise torsion.** Let
`m` be a maximal ideal of the reduced Artinian ring `Q` such that the coordinate base change of `C`
along `A → Q → Q ⧸ m` is acyclic. Let `ω₀`, `ω₁` be the exterior products of its standard bases,
`ξ₁` the functional on its odd determinant line with `ξ₁ ω₁ = 1`, and `η₀`, `η₁` the empty
exterior products `1` spanning the determinant lines of its trivial homology, with `ξ η₁ = 1`.
Then its readout sends `ω₀ ⊗ ξ₁` to the component in `Q ⧸ m` of the componentwise torsion of `C`
along `f`, times `η₀ ⊗ ξ`. -/
theorem parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul
    (m : MaximalSpectrum Q)
    (h : (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic)
    {ω₀ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 0)) =
      ExteriorAlgebra.ιMulti _ (n 0)
        (C.matrixBaseChangeBasis c ((Ideal.Quotient.mk m.asIdeal).comp f) 0))
    {ω₁ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1)) =
      ExteriorAlgebra.ιMulti _ (n 1)
        (C.matrixBaseChangeBasis c ((Ideal.Quotient.mk m.asIdeal).comp f) 1))
    {ξ₁ : Dual (Q ⧸ m.asIdeal)
      (detLine _ ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1))}
    (hξ₁ : ξ₁ ω₁ = 1)
    {η₀ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 0)) = 1)
    {η₁ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1)) = 1)
    {ξ : Dual (Q ⧸ m.asIdeal)
      (detLine _ ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1))}
    (hξ : ξ η₁ = 1) :
    (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) =
      Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) • (η₀ ⊗ₜ ξ) := by
  rw [mk_componentwiseParityTorsion]
  exact parityDetLineEquiv_tmul_eq_parityTorsion_smul h _ hω₀ hω₁ hξ₁ hη₀ hη₁ hξ

end Componentwise

end HomologicalComplex
