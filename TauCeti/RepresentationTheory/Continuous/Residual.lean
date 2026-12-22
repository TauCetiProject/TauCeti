/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRingAlgebra
public import TauCeti.RepresentationTheory.Continuous.BrauerNesbitt
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.BaseChange
public import TauCeti.RepresentationTheory.Continuous.Reduction
public import TauCeti.RepresentationTheory.Continuous.StableLattice.IntegralConj
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
import TauCeti.RepresentationTheory.Continuous.ResidualDescent
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The residual representation of a representation over `PadicAlgCl ℓ`

Let `Γ` be a compact group and `ρ` a continuous representation of `Γ` on a vector space `V` of
finite dimension `d` over `PadicAlgCl ℓ`, the algebraic closure of `ℚ_ℓ`. Let `κ = 𝓀[PadicAlgCl ℓ]`
be the residue field of `PadicAlgCl ℓ`, an algebraic closure of `𝔽_ℓ`, with the discrete topology.
For a large enough coefficient ring `O`, the integers of a finite extension of `ℚ_ℓ`, `ρ` is the
extension of scalars of a representation `u : Γ → GL_d(O)`
(`TauCeti.ContinuousRep.eventually_exists_iso_ofFramed`). The **residual representation**
`ρ.residual` is the semisimplification of the reduction of `u` to `κ`.

It does not depend on `O` and `u`. If `q` is a polynomial over the valuation ring of `PadicAlgCl ℓ`
with image `charpoly (ρ g)`, then `charpoly (ρ.residual g)` is the reduction of `q`
(`TauCeti.ContinuousRep.charpoly_residual_apply`), and by the Brauer–Nesbitt theorem this determines
the semisimple representation `ρ.residual` up to isomorphism.

## Main definitions

* `TauCeti.ContinuousRep.residual`: the residual representation, on the space `κ^d`.

## Main results

* `TauCeti.ContinuousRep.nonempty_iso_residual_of_iso_baseChange`: `ρ.residual` is the
  semisimplification of the reduction to `κ` of any form of `ρ` over a coefficient ring.
* `TauCeti.ContinuousRep.nonempty_iso_residual_semisimplification_baseChange_reduction`: for such
  a form `τ` over `O`, `ρ.residual` is `(κ ⊗ (k ⊗ τ))^ss`, where `k` is the residue field of `O`.
* `TauCeti.ContinuousRep.charpoly_residual_apply`, `TauCeti.ContinuousRep.det_residual_apply`:
  characteristic polynomials and determinants.
* `TauCeti.ContinuousRep.nonempty_iso_residual_iff`: the semisimple representations isomorphic to
  `ρ.residual` are those with the reduced characteristic polynomials.
* `TauCeti.ContinuousRep.finite_range_residual`: the image is finite.
* `TauCeti.ContinuousRep.nonempty_iso_residual_prod`,
  `TauCeti.ContinuousRep.nonempty_iso_residual_dual`,
  `TauCeti.ContinuousRep.nonempty_iso_residual_twist`,
  `TauCeti.ContinuousRep.nonempty_iso_residual_tprod`,
  `TauCeti.ContinuousRep.nonempty_iso_residual_res`: compatibility with direct sums, duals, twists,
  and, up to semisimplification, with tensor products and restriction.

## References

* G. Böckle, M. Harris, C. Khare and J. Thorne, *`\hat G`-local systems on smooth projective curves
  are potentially automorphic*, Definition 4.9.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, 6.12.
* K. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(μ_p)`*, §2.
-/

public section

noncomputable section

open Filter IsLocalRing Module Polynomial Valued
open scoped Kronecker TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {ℓ : ℕ} [Fact ℓ.Prime]
  [TopologicalSpace 𝓀[PadicAlgCl ℓ]] [DiscreteTopology 𝓀[PadicAlgCl ℓ]]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [FiniteDimensional (PadicAlgCl ℓ) V]
  [TopologicalSpace V] [IsModuleTopology (PadicAlgCl ℓ) V]

/-- The characteristic polynomials of a coefficient change of a framed representation. -/
private theorem charpoly_ofFramed_framedMap_apply {A B n : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] {f : A →+* B} (hf : Continuous f) (u : Γ →ₜ* GL n A) (g : Γ) :
    (ofFramed (framedMap f hf u) g).charpoly = (u g).val.charpoly.map f := by
  rw [ofFramed_apply_eq_toLin', coe_framedMap_apply, Matrix.toLin'_apply',
    Matrix.charpoly_mulVecLin, Matrix.charpoly_map]

/-- The characteristic polynomials of a tensor product, from polynomials over `S` lifting those of
the two factors. -/
private theorem charpoly_tprod_apply_eq_map {S A M N : Type*} [CommRing S] [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
    [Module.Finite A M] [TopologicalSpace M] [IsModuleTopology A M] [AddCommGroup N] [Module A N]
    [Module.Free A N] [Module.Finite A N] [TopologicalSpace N] [IsModuleTopology A N]
    [TopologicalSpace (M ⊗[A] N)] [IsModuleTopology A (M ⊗[A] N)] {ρ : ContinuousRep Γ A M}
    {σ : ContinuousRep Γ A N} {g : Γ} {f : S →+* A} {p q : S[X]} (hp : p.Monic) (hq : q.Monic)
    (hρ : (ρ g).charpoly = p.map f) (hσ : (σ g).charpoly = q.map f) :
    (ρ.tprod σ g).charpoly = (p.companion ⊗ₖ q.companion).charpoly.map f := by
  classical
  let b := Module.Free.chooseBasis A M
  let c := Module.Free.chooseBasis A N
  rw [← LinearMap.charpoly_toMatrix _ b] at hρ
  rw [← LinearMap.charpoly_toMatrix _ c] at hσ
  rw [← coe_toRepresentation, toRepresentation_tprod, Representation.tprod_apply,
    ← LinearMap.charpoly_toMatrix _ (b.tensorProduct c), TensorProduct.toMatrix_map]
  exact Matrix.charpoly_kronecker_eq_map_companion f hp hq hρ hσ

/-- The characteristic polynomials of a twist, from a polynomial `p` over `S` lifting that of the
representation and a lift `a` of the value of the character. -/
private theorem charpoly_twist_apply_eq_map {S A M : Type*} [CommRing S] [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
    [Module.Finite A M] [TopologicalSpace M] [IsModuleTopology A M] [ContinuousSMul A M]
    {ρ : ContinuousRep Γ A M} {χ : Γ →ₜ* Aˣ} {g : Γ} {f : S →+* A} {p : S[X]} {a : S}
    (hp : p.Monic) (hρ : (ρ g).charpoly = p.map f) (ha : f a = χ g) :
    (ρ.twist χ g).charpoly = (p.companion ⊗ₖ (X - C a).companion).charpoly.map f := by
  let _ : TopologicalSpace (M ⊗[A] A) := moduleTopology A _
  have : IsModuleTopology A (M ⊗[A] A) := ⟨rfl⟩
  rw [← (tprodOfCharacterIsoTwist ρ χ).charpoly_apply_eq]
  exact charpoly_tprod_apply_eq_map hp (monic_X_sub_C a) hρ
    (by rw [charpoly_ofCharacter_apply, ← ha, Polynomial.map_sub, map_X, map_C])

section Definition

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

private theorem exists_residual (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    ∃ σ : ContinuousRep Γ 𝓀[PadicAlgCl ℓ]
        (Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]),
      ∃ (O : PadicAlgCl.CoeffRing ℓ) (u : Γ →ₜ* GL (Fin (finrank (PadicAlgCl ℓ) V)) O.val),
        Nonempty (Iso (ofFramed (framedMap (algebraMap O.val (PadicAlgCl ℓ))
          O.continuous_algebraMap u)) ρ) ∧
        Nonempty (Iso σ (ofFramed (framedMap (algebraMap O.val 𝓀[PadicAlgCl ℓ])
          O.continuous_algebraMap_residueField u)).semisimplification) := by
  obtain ⟨O, u, hu⟩ := (eventually_exists_iso_ofFramed (finBasis (PadicAlgCl ℓ) V) ρ).exists
  let σ := (ofFramed (framedMap (algebraMap O.val 𝓀[PadicAlgCl ℓ])
    O.continuous_algebraMap_residueField u)).semisimplification
  -- A basis of the semisimplification moves it to the standard space.
  let b := finBasisOfFinrankEq 𝓀[PadicAlgCl ℓ] (TauCeti.semisimplification _ _)
    ((Representation.finrank_semisimplification (ofFramed (framedMap
      (algebraMap O.val 𝓀[PadicAlgCl ℓ]) O.continuous_algebraMap_residueField
        u)).toRepresentation).trans (finrank_fin_fun _))
  exact ⟨ofFramed (frame b σ), O, u, hu, ⟨ofFramedFrameIso b σ⟩⟩

/-- **The residual representation** of a continuous representation `ρ` of a compact group on a
vector space of dimension `d` over `PadicAlgCl ℓ`: the semisimplification of the reduction of a
representation in `GL_d(O)` whose extension of scalars is `ρ`, for a coefficient ring `O`. It is a
representation on `κ^d`, where `κ` is the residue field of `PadicAlgCl ℓ`, and it is well defined up
to isomorphism, by `TauCeti.ContinuousRep.nonempty_iso_residual_of_iso_baseChange`. -/
def residual (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    ContinuousRep Γ 𝓀[PadicAlgCl ℓ]
      (Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]) :=
  (exists_residual ρ).choose

/-- The construction of the residual representation: there are a coefficient ring `O` and a
representation `u` in `GL_d(O)` with extension of scalars `ρ`, such that `ρ.residual` is the
semisimplification of the reduction of `u`. -/
theorem exists_iso_residual (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    ∃ (O : PadicAlgCl.CoeffRing ℓ) (u : Γ →ₜ* GL (Fin (finrank (PadicAlgCl ℓ) V)) O.val),
      Nonempty (Iso (ofFramed (framedMap (algebraMap O.val (PadicAlgCl ℓ))
        O.continuous_algebraMap u)) ρ) ∧
      Nonempty (Iso ρ.residual (ofFramed (framedMap (algebraMap O.val 𝓀[PadicAlgCl ℓ])
        O.continuous_algebraMap_residueField u)).semisimplification) :=
  (exists_residual ρ).choose_spec

/-- The residual representation is semisimple. -/
instance isSemisimpleRepresentation_residual (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    ρ.residual.toRepresentation.IsSemisimpleRepresentation := by
  obtain ⟨O, u, -, ⟨e⟩⟩ := ρ.exists_iso_residual
  exact e.toRepresentationEquiv.isSemisimpleRepresentation_iff.2 inferInstance

/-- **Finite image.** The residual representation takes only finitely many values. -/
theorem finite_range_residual (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    (Set.range ρ.residual).Finite := by
  let b := Pi.basisFun 𝓀[PadicAlgCl ℓ] (Fin (finrank (PadicAlgCl ℓ) V))
  refine ((ResidualDescent.finite_range (map_continuous (frame b ρ.residual))).image
    fun P ↦ Matrix.toLin b b P.val).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, (congrArg (Matrix.toLin b b) (coe_frame_apply b ρ.residual g)).trans
    (Matrix.toLin_toMatrix b b _)⟩

end Definition

section Charpoly

omit [TopologicalSpace 𝓀[PadicAlgCl ℓ]] [DiscreteTopology 𝓀[PadicAlgCl ℓ]] in
/-- If a polynomial `r` over a coefficient ring and a polynomial `q` over the valuation ring of
`PadicAlgCl ℓ` agree over `PadicAlgCl ℓ`, then they have the same reduction. -/
private theorem map_residueField_eq_map_residue {O : PadicAlgCl.CoeffRing ℓ} {r : O.val[X]}
    {q : 𝒪[PadicAlgCl ℓ][X]} (h : q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) =
      r.map (algebraMap O.val (PadicAlgCl ℓ))) :
    r.map (algebraMap O.val 𝓀[PadicAlgCl ℓ]) = q.map (residue 𝒪[PadicAlgCl ℓ]) := by
  have h : q = r.map (algebraMap O.val 𝒪[PadicAlgCl ℓ]) := by
    refine map_injective _ (IsFractionRing.injective 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) ?_
    rw [h, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [h, Polynomial.map_map, ← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

omit [TopologicalSpace 𝓀[PadicAlgCl ℓ]] [DiscreteTopology 𝓀[PadicAlgCl ℓ]] in
/-- The characteristic polynomials of a continuous representation of a compact group over
`PadicAlgCl ℓ` have coefficients in the valuation ring. -/
theorem exists_map_eq_charpoly (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) (g : Γ) :
    ∃ q : 𝒪[PadicAlgCl ℓ][X], q.Monic ∧
      q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) = (ρ g).charpoly := by
  obtain ⟨O, u, ⟨e⟩⟩ := (eventually_exists_iso_ofFramed (finBasis (PadicAlgCl ℓ) V) ρ).exists
  refine ⟨(u g).val.charpoly.map (algebraMap O.val 𝒪[PadicAlgCl ℓ]),
    (Matrix.charpoly_monic _).map _, ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← e.charpoly_apply_eq,
    charpoly_ofFramed_framedMap_apply]

/-- **Characteristic polynomials of the residual representation.** If `q` is a polynomial over
the valuation ring of `PadicAlgCl ℓ` with image the characteristic polynomial of `ρ g`, then the
characteristic polynomial of `ρ.residual g` is the reduction of `q`. Such a `q` exists by
`TauCeti.ContinuousRep.exists_map_eq_charpoly`. -/
theorem charpoly_residual_apply (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) {g : Γ}
    {q : 𝒪[PadicAlgCl ℓ][X]}
    (hq : q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) = (ρ g).charpoly) :
    (ρ.residual g).charpoly = q.map (residue 𝒪[PadicAlgCl ℓ]) := by
  obtain ⟨O, u, ⟨e⟩, ⟨e'⟩⟩ := ρ.exists_iso_residual
  rw [← e.charpoly_apply_eq, charpoly_ofFramed_framedMap_apply] at hq
  rw [e'.charpoly_apply_eq, charpoly_semisimplification_apply, charpoly_ofFramed_framedMap_apply,
    map_residueField_eq_map_residue hq]

/-- **Determinants of the residual representation.** If `a` in the valuation ring of `PadicAlgCl ℓ`
is the determinant of `ρ g`, then the determinant of `ρ.residual g` is the residue of `a`. -/
theorem det_residual_apply (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) {g : Γ} {a : 𝒪[PadicAlgCl ℓ]}
    (ha : (a : PadicAlgCl ℓ) = LinearMap.det (ρ g)) :
    LinearMap.det (ρ.residual g) = residue 𝒪[PadicAlgCl ℓ] a := by
  obtain ⟨q, -, hq⟩ := ρ.exists_map_eq_charpoly g
  have h : a = (-1) ^ finrank (PadicAlgCl ℓ) V * q.coeff 0 := by
    refine Subtype.ext (ha.trans ?_)
    rw [LinearMap.det_eq_sign_charpoly_coeff, ← hq, coeff_map]
    push_cast
    rfl
  rw [LinearMap.det_eq_sign_charpoly_coeff, ρ.charpoly_residual_apply hq, coeff_map, h,
    finrank_fin_fun, map_mul, map_pow, map_neg, map_one]

variable {W : Type*} [AddCommGroup W] [Module 𝓀[PadicAlgCl ℓ] W]
  [FiniteDimensional 𝓀[PadicAlgCl ℓ] W] [TopologicalSpace W]
  [IsModuleTopology 𝓀[PadicAlgCl ℓ] W]

/-- **Characterization of the residual representation.** A semisimple continuous representation over
the residue field of `PadicAlgCl ℓ` is isomorphic to `ρ.residual` if and only if its characteristic
polynomials are the reductions of those of `ρ`. -/
theorem nonempty_iso_residual_iff (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V)
    (σ : ContinuousRep Γ 𝓀[PadicAlgCl ℓ] W) [σ.toRepresentation.IsSemisimpleRepresentation] :
    Nonempty (Iso ρ.residual σ) ↔ ∀ (g : Γ) (q : 𝒪[PadicAlgCl ℓ][X]),
      q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) = (ρ g).charpoly →
        (σ g).charpoly = q.map (residue 𝒪[PadicAlgCl ℓ]) := by
  refine ⟨fun ⟨e⟩ g q hq ↦ ?_, fun h ↦ nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_⟩
  · rw [← e.charpoly_apply_eq, ρ.charpoly_residual_apply hq]
  · obtain ⟨q, -, hq⟩ := ρ.exists_map_eq_charpoly g
    rw [ρ.charpoly_residual_apply hq, h g q hq]

/-- The residual representation is isomorphic to the semisimplification of `σ` if the
characteristic polynomials of `σ` are the reductions of those of `ρ`. -/
theorem nonempty_iso_residual_semisimplification_iff [ContinuousAdd W]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) (σ : ContinuousRep Γ 𝓀[PadicAlgCl ℓ] W) :
    Nonempty (Iso ρ.residual σ.semisimplification) ↔ ∀ (g : Γ) (q : 𝒪[PadicAlgCl ℓ][X]),
      q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) = (ρ g).charpoly →
        (σ g).charpoly = q.map (residue 𝒪[PadicAlgCl ℓ]) := by
  simp only [nonempty_iso_residual_iff, charpoly_semisimplification_apply]

/-- **The residual representation can be computed from any integral form.** If the continuous
representation `ρ` is the extension of scalars of a representation `τ` on a finite free module
over a coefficient ring `O`, then `ρ.residual` is the semisimplification of the reduction
`κ ⊗[O] τ`. -/
theorem nonempty_iso_residual_of_iso_baseChange (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V)
    {O : PadicAlgCl.CoeffRing ℓ} {M : Type*} [AddCommGroup M] [Module O.val M]
    [Module.Free O.val M] [Module.Finite O.val M] [TopologicalSpace M] [IsModuleTopology O.val M]
    [TopologicalSpace (PadicAlgCl ℓ ⊗[O.val] M)]
    [IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] M)]
    [TopologicalSpace (𝓀[PadicAlgCl ℓ] ⊗[O.val] M)] [ContinuousAdd (𝓀[PadicAlgCl ℓ] ⊗[O.val] M)]
    [IsModuleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] M)]
    (τ : ContinuousRep Γ O.val M) (e : Iso (τ.baseChange (PadicAlgCl ℓ)) ρ) :
    Nonempty (Iso ρ.residual (τ.baseChange 𝓀[PadicAlgCl ℓ]).semisimplification) := by
  refine (nonempty_iso_residual_semisimplification_iff _ _).2 fun g q hq ↦ ?_
  rw [← e.charpoly_apply_eq, charpoly_baseChange_apply] at hq
  rw [charpoly_baseChange_apply, map_residueField_eq_map_residue hq]

/-- **The residual representation through the finite residue field.** If `ρ` is the extension of
scalars of a representation `τ` over a coefficient ring `O` with residue field `k`, then
`ρ.residual` is the semisimplification of the extension to `κ` of the reduction `k ⊗[O] τ`. -/
theorem nonempty_iso_residual_semisimplification_baseChange_reduction
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) {O : PadicAlgCl.CoeffRing ℓ} {M : Type*}
    [AddCommGroup M] [Module O.val M] [Module.Free O.val M] [Module.Finite O.val M]
    [TopologicalSpace M] [IsModuleTopology O.val M] [TopologicalSpace (PadicAlgCl ℓ ⊗[O.val] M)]
    [IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] M)]
    [TopologicalSpace (ResidueField O.val)] [IsTopologicalRing (ResidueField O.val)]
    [ContinuousSMul O.val (ResidueField O.val)]
    [ContinuousSMul (ResidueField O.val) 𝓀[PadicAlgCl ℓ]]
    [TopologicalSpace (ResidueField O.val ⊗[O.val] M)]
    [IsModuleTopology (ResidueField O.val) (ResidueField O.val ⊗[O.val] M)]
    [TopologicalSpace (𝓀[PadicAlgCl ℓ] ⊗[ResidueField O.val] (ResidueField O.val ⊗[O.val] M))]
    [ContinuousAdd (𝓀[PadicAlgCl ℓ] ⊗[ResidueField O.val] (ResidueField O.val ⊗[O.val] M))]
    [IsModuleTopology 𝓀[PadicAlgCl ℓ]
      (𝓀[PadicAlgCl ℓ] ⊗[ResidueField O.val] (ResidueField O.val ⊗[O.val] M))]
    (τ : ContinuousRep Γ O.val M) (e : Iso (τ.baseChange (PadicAlgCl ℓ)) ρ) :
    Nonempty (Iso ρ.residual (τ.reduction.baseChange 𝓀[PadicAlgCl ℓ]).semisimplification) := by
  refine (nonempty_iso_residual_semisimplification_iff _ _).2 fun g q hq ↦ ?_
  rw [← e.charpoly_apply_eq, charpoly_baseChange_apply] at hq
  rw [charpoly_baseChange_apply, charpoly_baseChange_apply, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq, map_residueField_eq_map_residue hq]

end Charpoly

section Operations

variable [IsTopologicalGroup Γ] [CompactSpace Γ]
  {W : Type*} [AddCommGroup W] [Module (PadicAlgCl ℓ) W] [FiniteDimensional (PadicAlgCl ℓ) W]
  [TopologicalSpace W] [IsModuleTopology (PadicAlgCl ℓ) W]

/-- Representations with the same characteristic polynomials, in particular isomorphic ones, have
isomorphic residual representations. -/
theorem nonempty_iso_residual_of_charpoly_eq {ρ : ContinuousRep Γ (PadicAlgCl ℓ) V}
    {σ : ContinuousRep Γ (PadicAlgCl ℓ) W} (h : ∀ g, (ρ g).charpoly = (σ g).charpoly) :
    Nonempty (Iso ρ.residual σ.residual) :=
  (nonempty_iso_residual_iff _ _).2 fun g _ hq ↦ σ.charpoly_residual_apply (hq.trans (h g))

/-- Isomorphic representations have isomorphic residual representations. -/
theorem nonempty_iso_residual_of_iso {ρ : ContinuousRep Γ (PadicAlgCl ℓ) V}
    {σ : ContinuousRep Γ (PadicAlgCl ℓ) W} (e : Iso ρ σ) : Nonempty (Iso ρ.residual σ.residual) :=
  nonempty_iso_residual_of_charpoly_eq fun g ↦ e.charpoly_apply_eq g

variable (Γ V) in
/-- The residual representation of a trivial representation is trivial. -/
theorem nonempty_iso_residual_trivial :
    Nonempty (Iso (trivial Γ (PadicAlgCl ℓ) V).residual
      (trivial Γ 𝓀[PadicAlgCl ℓ] (Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]))) := by
  have : (trivial Γ 𝓀[PadicAlgCl ℓ] (Fin (finrank (PadicAlgCl ℓ) V) →
      𝓀[PadicAlgCl ℓ])).toRepresentation.IsSemisimpleRepresentation := by
    rw [toRepresentation_trivial]
    infer_instance
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  rw [charpoly_residual_apply (q := (X - 1) ^ finrank (PadicAlgCl ℓ) V) _ (by simp)]
  simp

/-- **Characters.** The residual representation of a character `χ` with values in `(PadicAlgCl ℓ)ˣ`
is the character `ψ` such that `ψ g` is the residue of `χ g`. -/
theorem nonempty_iso_residual_ofCharacter {χ : Γ →ₜ* (PadicAlgCl ℓ)ˣ}
    {ψ : Γ →ₜ* 𝓀[PadicAlgCl ℓ]ˣ} (h : ∀ g, ∃ a : 𝒪[PadicAlgCl ℓ],
      (a : PadicAlgCl ℓ) = χ g ∧ residue 𝒪[PadicAlgCl ℓ] a = ψ g) :
    Nonempty (Iso (ofCharacter χ).residual (ofCharacter ψ)) := by
  have : (ofCharacter ψ).toRepresentation.IsSemisimpleRepresentation := by
    rw [toRepresentation_ofCharacter]
    infer_instance
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨a, ha, ha'⟩ := h g
  rw [charpoly_residual_apply (q := X - C a) _ ?_, charpoly_ofCharacter_apply, ← ha']
  · simp
  · rw [charpoly_ofCharacter_apply, ← ha, Polynomial.map_sub, map_X, map_C]
    -- The structure map of the subring `𝒪[PadicAlgCl ℓ]` is the coercion.
    rfl

/-- **Direct sums.** `residual (V ⊕ W) ≅ residual V ⊕ residual W`. -/
theorem nonempty_iso_residual_prod (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V)
    (σ : ContinuousRep Γ (PadicAlgCl ℓ) W) :
    Nonempty (Iso (ρ.prod σ).residual (ρ.residual.prod σ.residual)) := by
  have : (ρ.residual.prod σ.residual).toRepresentation.IsSemisimpleRepresentation := by
    rw [toRepresentation_prod]
    infer_instance
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨p, -, hp⟩ := ρ.exists_map_eq_charpoly g
  obtain ⟨q, -, hq⟩ := σ.exists_map_eq_charpoly g
  rw [charpoly_residual_apply (q := p * q) _ (by rw [Polynomial.map_mul, hp, hq,
    charpoly_prod_apply]), charpoly_prod_apply, ρ.charpoly_residual_apply hp,
    σ.charpoly_residual_apply hq, Polynomial.map_mul]

/-- **Contragredients.** `residual (V^∨) ≅ (residual V)^∨`. -/
theorem nonempty_iso_residual_dual [TopologicalSpace (Dual (PadicAlgCl ℓ) V)]
    [IsModuleTopology (PadicAlgCl ℓ) (Dual (PadicAlgCl ℓ) V)]
    [TopologicalSpace (Dual 𝓀[PadicAlgCl ℓ]
      (Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]))]
    [IsModuleTopology 𝓀[PadicAlgCl ℓ] (Dual 𝓀[PadicAlgCl ℓ]
      (Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]))]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    Nonempty (Iso ρ.dual.residual ρ.residual.dual) := by
  have : ρ.residual.dual.toRepresentation.IsSemisimpleRepresentation := by
    rw [toRepresentation_dual]
    infer_instance
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨q, -, hq⟩ := ρ.exists_map_eq_charpoly g⁻¹
  rw [charpoly_dual_apply, ρ.charpoly_residual_apply hq,
    charpoly_residual_apply _ (hq.trans (ρ.charpoly_dual_apply g).symm)]

/-- **Tensor products.** `residual (V ⊗ W) ≅ (residual V ⊗ residual W)^ss`. The tensor product of
semisimple representations in characteristic `ℓ` need not be semisimple. -/
theorem nonempty_iso_residual_tprod [TopologicalSpace (V ⊗[PadicAlgCl ℓ] W)]
    [IsModuleTopology (PadicAlgCl ℓ) (V ⊗[PadicAlgCl ℓ] W)]
    [TopologicalSpace ((Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]) ⊗[𝓀[PadicAlgCl ℓ]]
      (Fin (finrank (PadicAlgCl ℓ) W) → 𝓀[PadicAlgCl ℓ]))]
    [ContinuousAdd ((Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ]) ⊗[𝓀[PadicAlgCl ℓ]]
      (Fin (finrank (PadicAlgCl ℓ) W) → 𝓀[PadicAlgCl ℓ]))]
    [IsModuleTopology 𝓀[PadicAlgCl ℓ] ((Fin (finrank (PadicAlgCl ℓ) V) → 𝓀[PadicAlgCl ℓ])
      ⊗[𝓀[PadicAlgCl ℓ]] (Fin (finrank (PadicAlgCl ℓ) W) → 𝓀[PadicAlgCl ℓ]))]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) (σ : ContinuousRep Γ (PadicAlgCl ℓ) W) :
    Nonempty (Iso (ρ.tprod σ).residual (ρ.residual.tprod σ.residual).semisimplification) := by
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨p, hpm, hp⟩ := ρ.exists_map_eq_charpoly g
  obtain ⟨q, hqm, hq⟩ := σ.exists_map_eq_charpoly g
  rw [charpoly_semisimplification_apply, charpoly_tprod_apply_eq_map hpm hqm
    (ρ.charpoly_residual_apply hp) (σ.charpoly_residual_apply hq)]
  exact charpoly_residual_apply _ (charpoly_tprod_apply_eq_map hpm hqm hp.symm hq.symm).symm

/-- **Twists.** `residual (V(χ)) ≅ (residual V)(ψ)` for the character `ψ` such that `ψ g` is the
residue of `χ g`. -/
theorem nonempty_iso_residual_twist [ContinuousSMul (PadicAlgCl ℓ) V]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) {χ : Γ →ₜ* (PadicAlgCl ℓ)ˣ}
    {ψ : Γ →ₜ* 𝓀[PadicAlgCl ℓ]ˣ} (h : ∀ g, ∃ a : 𝒪[PadicAlgCl ℓ],
      (a : PadicAlgCl ℓ) = χ g ∧ residue 𝒪[PadicAlgCl ℓ] a = ψ g) :
    Nonempty (Iso (ρ.twist χ).residual (ρ.residual.twist ψ)) := by
  have : (ρ.residual.twist ψ).toRepresentation.IsSemisimpleRepresentation := by
    rw [toRepresentation_twist]
    infer_instance
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨p, hpm, hp⟩ := ρ.exists_map_eq_charpoly g
  obtain ⟨a, ha, ha'⟩ := h g
  rw [charpoly_twist_apply_eq_map hpm (ρ.charpoly_residual_apply hp) ha']
  exact charpoly_residual_apply _ (charpoly_twist_apply_eq_map hpm hp.symm ha).symm

/-- **Restriction.** `residual (Res V) ≅ (Res (residual V))^ss` along a continuous homomorphism of
compact groups, for instance the inclusion of a closed subgroup. The outer semisimplification is
needed: the standard representation of `S₃` over `PadicAlgCl 2` has irreducible residual
representation, whose restriction to a subgroup of order `2` is not semisimple. -/
theorem nonempty_iso_residual_res {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [IsTopologicalGroup Γ'] [CompactSpace Γ'] (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V)
    (φ : Γ' →ₜ* Γ) :
    Nonempty (Iso (ρ.res φ).residual (ρ.residual.res φ).semisimplification) := by
  refine nonempty_iso_of_charpoly_eq _ _ fun g ↦ ?_
  obtain ⟨q, -, hq⟩ := ρ.exists_map_eq_charpoly (φ g)
  rw [charpoly_semisimplification_apply, res_apply, ρ.charpoly_residual_apply hq]
  exact charpoly_residual_apply _ (by rw [res_apply, hq])

end Operations

end TauCeti.ContinuousRep
