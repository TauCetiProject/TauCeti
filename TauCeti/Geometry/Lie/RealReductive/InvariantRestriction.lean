/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Lie.RealReductive.MaximalAbelian
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import TauCeti.Algebra.Lie.Hom
import TauCeti.Algebra.Lie.InvariantForm.IntegralRestriction
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.BaseChange
import TauCeti.RepresentationTheory.SymmetricAlgebra.BaseChange
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Restriction of invariant polynomials for a real reductive group

Let `G` be a real reductive Lie group with a reductive Cartan datum: a Cartan involution `θ` with
fixed subgroup `K`, the Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`, and an invariant form `B`. Let `𝔞` be a
subspace of `𝔭`, `r : 𝔤 → 𝔞` the orthogonal projection for `B`, and `π : 𝔤 → 𝔤` the projection onto
`𝔭` along `𝔨`. The form identifies the symmetric algebra `S(𝔤 ⊗ ℂ)` with the complex polynomial
functions on `𝔤`. In these terms `S(r)` and `S(π)` are the restrictions of functions to `𝔞` and to
`𝔭`. This file proves two properties of these restrictions.

* If `𝔞` is abelian, then `S(𝔞 ⊗ ℂ)` is integral over the image of the elements of `S(𝔤 ⊗ ℂ)`
  invariant under `𝔤` and under a given subgroup of `G`
  (`TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_invariants_complexAd`). In the matrix model of
  `G` the elements of `𝔞` are commuting symmetric matrices, so they are diagonal in a common basis,
  and `TauCeti.isIntegral_map_invariants` applies.
* If `𝔞` is maximal abelian in `𝔭`, and `S(r)` kills all the `K`-translates of `p`, then `S(π)`
  kills `p` (`TauCeti.Lie.ReductiveCartanDatum.map_cartanPProjection_eq_zero`). This is the
  polynomial form of `Ad(K) 𝔞 = 𝔭`, that is of `TauCeti.Lie.CartanInvolution.exists_Ad_mem`.

These are the two facts on real reductive groups in Harish-Chandra's proof that finitely generated
`(𝔤, K)`-modules on which the centre of `U(𝔤)` acts through a finite-dimensional algebra are
admissible.

The Cartan decomposition lives on left-invariant derivations, and the adjoint action
`TauCeti.Lie.complexAd` on the tangent space at `1`. The final statements therefore contain the
identification `TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra` of the two.

## Main results

* `TauCeti.Lie.CartanInvolution.exists_basis_lieHom_mulVec_eq_smul`: an abelian subspace of `𝔭` acts
  diagonally in some basis of the matrix model.
* `TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_invariants_complexAd`: integrality of `S(𝔞 ⊗ ℂ)`
  over the restrictions of the invariants.
* `TauCeti.Lie.ReductiveCartanDatum.map_cartanPProjection_eq_zero`: a polynomial whose
  `K`-translates vanish on `𝔞` vanishes on `𝔭`.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapters VI and VII.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

noncomputable section

open Module TauCeti.SymmetricAlgebra
open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}

namespace CartanInvolution

variable {D : CartanInvolution I G}

/-- **An abelian subspace of `𝔭` is diagonalisable** in the matrix model: its elements are commuting
symmetric matrices, so they have a common basis of eigenvectors. -/
theorem exists_basis_lieHom_mulVec_eq_smul (h𝔞 : 𝔞 ≤ D.differential.cartanP)
    (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0) :
    ∃ (c : Basis (Fin D.model.N) ℝ (Fin D.model.N → ℝ)) (χ : Fin D.model.N → 𝔞 → ℝ),
      ∀ (X : 𝔞) i, (D.model.lieHom I X).mulVec (c i) = χ i X • c i := by
  have hS (X : 𝔞) : (Matrix.toEuclideanLin (D.model.lieHom I X)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2
      (D.mem_cartanP_differential_iff_isSelfAdjoint.1 (h𝔞 X.property))
  have hC : Pairwise (Function.onFun Commute fun X : 𝔞 ↦
      Matrix.toEuclideanLin (D.model.lieHom I (X : LeftInvariantDerivation I G))) := by
    intro X Y _
    have h : Commute (D.model.lieHom I X) (D.model.lieHom I Y) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, hab X X.property Y Y.property, map_zero]
    simpa [Matrix.toLpLin_mul_same, Function.onFun, Commute, SemiconjBy,
      Module.End.mul_eq_comp] using congr(Matrix.toEuclideanLin $(h.eq))
  obtain ⟨b, μ, hb⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (κ := Fin D.model.N) hS hC (by simp)
  refine ⟨b.toBasis.map (WithLp.linearEquiv 2 ℝ _), fun i X ↦ μ X i, fun X i ↦ ?_⟩
  simpa using congr(WithLp.linearEquiv 2 ℝ _ $(hb X i))

end CartanInvolution

namespace ReductiveCartanDatum

variable (D : ReductiveCartanDatum I G)

/-- **Linear forms on `𝔭` factor through `𝔞` after a translation.** Let `𝔞` be maximal abelian in
`𝔭`. For every linear form `φ` on `𝔤` there is some `k` in `K` such that `φ ∘ π` is a linear form in
`r (Ad k X)`, where `π` and `r` are the projections onto `𝔭` and `𝔞`. Indeed `φ ∘ π` is `B (Y, ·)`
for some `Y` in `𝔭`, and some `Ad k` carries `Y` into `𝔞`. -/
theorem exists_dual_comp_cartanPProjection_eq
    (h : D.differential.IsMaximalAbelianInP 𝔞) (φ : Dual ℝ (LeftInvariantDerivation I G)) :
    ∃ k : D.fixedSubgroup, ∃ ψ : Dual ℝ 𝔞, ∀ X,
      φ (D.differential.cartanPProjection two_ne_zero.isUnit D.involutive_differential X) =
        ψ (D.orthogonalProjection h.le_cartanP (Ad (I := I) (k : G) X)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let Z := (D.form.toDual D.nondegenerate_form).symm φ
  have hZ (X) : D.form Z X = φ X := LinearMap.BilinForm.apply_toDual_symm_apply φ X
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let π := D.differential.cartanPProjection two_ne_zero.isUnit D.involutive_differential
  have hπ (X) : π X ∈ D.differential.cartanP := LieEquiv.cartanPProjection_mem_cartanP _ _ X
  obtain ⟨k, hk, hkZ⟩ := CartanInvolution.exists_Ad_mem h (hπ Z)
  refine ⟨⟨k, Subgroup.ambientConnectedComponentOfOne_le _ hk⟩,
    LinearMap.flip D.form (Ad (I := I) k (π Z)) ∘ₗ 𝔞.subtype, fun X ↦ ?_⟩
  have h₁ := D.form_orthogonalProjection h.le_cartanP (Ad (I := I) k X) ⟨_, hkZ⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.flip_apply]
  rw [h₁, D.form_Ad, ← D.form_cartanPProjection X (hπ Z), ← hZ,
    ← D.form_cartanPProjection Z (hπ X)]
  exact D.isSymm_form.eq _ _

/-! ### Restriction of invariants -/

section Tangent

variable (h𝔞 : 𝔞 ≤ D.differential.cartanP) (h₁ : I.IsInteriorPoint (1 : G))

/-- **Integrality over the restrictions of invariants, over the reals.** For an abelian subspace `𝔞`
of `𝔭` and a subgroup `K` of `G`, the algebra `S(𝔞)` is integral over the image of the elements of
`S(𝔤)` invariant under `𝔤` and `K`, under the map induced by the orthogonal projection `𝔤 → 𝔞`. -/
theorem isIntegral_map_invariants_adjointRepresentation (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0)
    (K : Subgroup G) :
    Algebra.IsIntegral
      ((Representation.symmetricAlgebraInvariants ((adjointRepresentation ℝ I G).comp K.subtype) ⊓
        lieInvariants ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G)).map
        (SymmetricAlgebra.map ℝ (D.orthogonalProjection h𝔞 ∘ₗ
          (leftInvariantDerivationLieEquivGroupLieAlgebra h₁).symm.toLinearEquiv.toLinearMap)))
      (SymmetricAlgebra ℝ 𝔞) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨c, χ, hc⟩ := D.exists_basis_lieHom_mulVec_eq_smul h𝔞 hab
  let f : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Matrix (Fin D.model.N) (Fin D.model.N) ℝ :=
    (D.model.lieHom I).comp (e.symm : GroupLieAlgebra I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G)
  let : LieRingModule (GroupLieAlgebra I G) (Fin D.model.N → ℝ) := .compLieHom _ f
  have : LieModule ℝ (GroupLieAlgebra I G) (Fin D.model.N → ℝ) := .compLieHom _ f
  have hf (x : GroupLieAlgebra I G) (v : Fin D.model.N → ℝ) :
      ⁅x, v⁆ = (D.model.lieHom I (e.symm x)).mulVec v := by
    rw [LieRingModule.compLieHom_apply, Matrix.lie_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  let ρ : Representation ℝ K (Fin D.model.N → ℝ) :=
    ((Matrix.toLinAlgEquiv' : _ ≃ₐ[ℝ] _).toMulEquiv.toMonoidHom.comp
      ((Units.coeHom _).comp D.model.toGL.toMonoidHom)).comp K.subtype
  have hρ (g : K) (v) : ρ g v = (D.model.toGL (g : G)).val.mulVec v := by
    simp [ρ]
  have hAd (g : G) (x) : e.symm (adjointRepresentation ℝ I G g x) = Ad (I := I) g (e.symm x) := by
    simp [e]
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) := .congr e.toLinearEquiv D.form
  have hB (x y) : B x y = D.form (e.symm x) (e.symm y) :=
    LinearMap.BilinForm.congr_apply _ _ _ _
  refine isIntegral_map_invariants (ρ := ρ) (B := B)
    (j := e.toLinearEquiv.toLinearMap ∘ₗ 𝔞.subtype) (fun g x v ↦ ?_)
    (D.nondegenerate_form.congr _) (fun x y z ↦ ?_)
    (Representation.isInvariantForm_iff.2 fun g x y ↦ ?_) (fun x q ↦ ?_) c χ (fun q i ↦ ?_)
    fun q hq ↦ ?_
  · rw [hf, hf, hρ, hρ, MonoidHom.comp_apply, hAd, D.model.lieHom_Ad]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [hB, hB, LieEquiv.map_lie, LieEquiv.map_lie, D.lieInvariant_form]
  · rw [hB, hB, MonoidHom.comp_apply, hAd, hAd, D.form_Ad]
  · rw [hB, hB]
    simp [e]
  · rw [hf]
    simpa [e] using hc q i
  · refine Subtype.ext <| D.model.lieHom_injective (I := I) <| Matrix.toLin'.injective <|
      c.ext fun i ↦ ?_
    simp [hc, hq]

/-- **Integrality over the restrictions of invariants.** For an abelian subspace `𝔞` of `𝔭` and a
subgroup `K` of `G`, the algebra `S(𝔞 ⊗ ℂ)` is integral over the image of the elements of
`S(𝔤 ⊗ ℂ)` invariant under `𝔤 ⊗ ℂ` and `K`, under the map induced by the orthogonal projection
`𝔤 → 𝔞`. -/
theorem isIntegral_map_invariants_complexAd (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0)
    (K : Subgroup G) :
    Algebra.IsIntegral
      ((Representation.symmetricAlgebraInvariants ((complexAd I G).comp K.subtype) ⊓
        lieInvariants ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (ℂ ⊗[ℝ] GroupLieAlgebra I G)).map
        (SymmetricAlgebra.map ℂ ((D.orthogonalProjection h𝔞 ∘ₗ
          (leftInvariantDerivationLieEquivGroupLieAlgebra
            h₁).symm.toLinearEquiv.toLinearMap).baseChange ℂ)))
      (SymmetricAlgebra ℂ (ℂ ⊗[ℝ] 𝔞)) := by
  have := D.isIntegral_map_invariants_adjointRepresentation h𝔞 h₁ hab K
  refine isIntegral_map_baseChange ℂ _ (J := Representation.symmetricAlgebraInvariants
    ((adjointRepresentation ℝ I G).comp K.subtype) ⊓ lieInvariants ℝ _ _) (fun p hp ↦
    ⟨?_, scalarTensorBialgEquiv_tmul_mem_lieInvariants ℂ 1 hp.2⟩)
  simpa [complexAd_def] using
    Representation.scalarTensorBialgEquiv_lTensor_val_mem_symmetricAlgebraInvariants (S := ℂ)
      ((adjointRepresentation ℝ I G).comp K.subtype) (1 ⊗ₜ ⟨p, hp.1⟩)

/-- **Polynomials whose translates vanish on `𝔞` vanish on `𝔭`.** Let `𝔞` be maximal abelian in `𝔭`,
and let `K` be the fixed subgroup of the Cartan involution. If all the `K`-translates of
`p : S(𝔤 ⊗ ℂ)` are killed by the map induced by the orthogonal projection `𝔤 → 𝔞`, then `p` is
killed by the map induced by the projection of `𝔤` onto `𝔭` along `𝔨`. This is the polynomial form
of `Ad(K) 𝔞 = 𝔭`. -/
theorem map_cartanPProjection_eq_zero (h : D.differential.IsMaximalAbelianInP 𝔞)
    {p : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hp : ∀ k : D.fixedSubgroup,
      SymmetricAlgebra.map ℂ ((D.orthogonalProjection h.le_cartanP ∘ₗ
          (leftInvariantDerivationLieEquivGroupLieAlgebra
            h₁).symm.toLinearEquiv.toLinearMap).baseChange ℂ)
        (Representation.symmetricAlgebra ((complexAd I G).comp D.fixedSubgroup.subtype) k p) = 0) :
    SymmetricAlgebra.map ℂ
      (((leftInvariantDerivationLieEquivGroupLieAlgebra h₁).toLinearEquiv.conj
        (D.differential.cartanPProjection two_ne_zero.isUnit
          D.involutive_differential)).baseChange ℂ) p = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  refine map_baseChange_eq_zero ℂ (fun k : D.fixedSubgroup ↦
    (D.orthogonalProjection h.le_cartanP ∘ₗ e.symm.toLinearEquiv.toLinearMap) ∘ₗ
      adjointRepresentation ℝ I G k) _ (fun q hq ↦ ?_) fun k ↦ ?_
  · refine map_eq_zero_of_forall_dual_comp_eq _ _ (fun φ ↦ ?_) hq
    obtain ⟨k, ψ, hψ⟩ :=
      D.exists_dual_comp_cartanPProjection_eq h (φ ∘ₗ e.toLinearEquiv.toLinearMap)
    refine ⟨k, ψ, LinearMap.ext fun x ↦ ?_⟩
    have hAd : e.symm (adjointRepresentation ℝ I G k x) = Ad (I := I) (k : G) (e.symm x) := by
      simp [e]
    simpa only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
      ← LieEquiv.toLinearEquiv_symm, LieEquiv.coe_toLinearEquiv, ← hAd] using hψ (e.symm x)
  · have hk := hp k
    rw [Representation.symmetricAlgebra_apply, MonoidHom.comp_apply] at hk
    rw [LinearMap.baseChange_comp, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply,
      ← Representation.baseChange_apply, ← complexAd_def]
    exact hk

end Tangent

end ReductiveCartanDatum

end TauCeti.Lie
