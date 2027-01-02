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
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Algebra.Lie.Hom
import TauCeti.Algebra.Lie.InvariantForm.IntegralRestriction
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.BaseChange
import TauCeti.RepresentationTheory.SymmetricAlgebra.BaseChange
import Mathlib.Algebra.Lie.Matrix

/-!
# Restriction of invariant polynomials for a real reductive group

Let `G` be a real reductive Lie group with a reductive Cartan datum: a Cartan involution `θ` with
fixed subgroup `K`, the Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`, and an invariant form `B`. Let `𝔞` be a
subspace of `𝔭`, `r : 𝔤 → 𝔞` the orthogonal projection for `B`, and `π : 𝔤 → 𝔤` the projection onto
`𝔭` along `𝔨`. The form identifies the symmetric algebra `S(𝔤 ⊗ ℂ)` with the complex polynomial
functions on `𝔤`. In these terms `S(r)` and `S(π)` are the restrictions of functions to `𝔞` and to
`𝔭`. This file proves two properties of these restrictions, and describes the kernel of `r`.

* If `𝔞` is abelian, then `S(𝔞 ⊗ ℂ)` is integral over the image of the elements of `S(𝔤 ⊗ ℂ)`
  invariant under `𝔤` and under a given subgroup of `G`
  (`TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_invariants_complexAd`). In the matrix model of
  `G` the elements of `𝔞` are commuting symmetric matrices, so they are diagonal in a common basis,
  and `TauCeti.isIntegral_map_invariants` applies. The same is stated for the invariants of the Lie
  algebra of left-invariant derivations
  (`TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_lieInvariants`).
* If `𝔞` is maximal abelian in `𝔭`, and `S(r)` kills all the translates of `p` by the identity
  component `K⁰` of `K`, then `S(π)` kills `p`
  (`TauCeti.Lie.ReductiveCartanDatum.map_cartanPProjection_eq_zero`). This is the polynomial form of
  `Ad(K⁰) 𝔞 = 𝔭`, that is of `TauCeti.Lie.CartanInvolution.exists_Ad_mem`.
* If `𝔞` is maximal abelian in `𝔭` and `X₀ ∈ 𝔞` is regular, the kernel of `r` lies in the sum of `𝔨`
  and of the eigenspaces of `ad X₀` with nonzero eigenvalue.

The first two are the facts on real reductive groups in Harish-Chandra's proof that finitely
generated `(𝔤, K)`-modules on which the centre of `U(𝔤)` acts through a finite-dimensional algebra
are admissible.

The Cartan decomposition lives on left-invariant derivations, and the adjoint action
`TauCeti.Lie.complexAd` on the tangent space at `1`. The final statements therefore contain the
identification `TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra` of the two.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_invariants_complexAd`: integrality of `S(𝔞 ⊗ ℂ)`
  over the restrictions of the invariants.
* `TauCeti.Lie.ReductiveCartanDatum.isIntegral_map_lieInvariants`: the same for the invariants of
  the Lie algebra of left-invariant derivations.
* `TauCeti.Lie.ReductiveCartanDatum.mem_sup_iSup_eigenspace_ad_of_orthogonalProjectionOnto_eq_zero`:
  the kernel of the projection onto `𝔞` is contained in the sum of `𝔨` and of the eigenspaces of
  `ad X₀` with nonzero eigenvalue, for `X₀ ∈ 𝔞` regular.
* `TauCeti.Lie.ReductiveCartanDatum.map_cartanPProjection_eq_zero`: a polynomial whose
  `K⁰`-translates vanish on `𝔞` vanishes on `𝔭`.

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

namespace ReductiveCartanDatum

variable (D : ReductiveCartanDatum I G)

/-- **Linear forms on `𝔭` factor through `𝔞` after a translation.** Let `𝔞` be maximal abelian in
`𝔭`. For every linear form `φ` on `𝔤` there is some `k` in the identity component `K⁰` of the fixed
subgroup of the Cartan involution such that `φ ∘ π` is a linear form in `r (Ad k X)`, where `π` and
`r` are the projections onto `𝔭` and `𝔞`. Indeed `φ ∘ π` is `B (Y, ·)` for some `Y` in `𝔭`, and some
`Ad k` carries `Y` into `𝔞`. -/
theorem exists_dual_comp_cartanPProjection_eq [IsTopologicalGroup G]
    (h : D.differential.IsMaximalAbelianInP 𝔞) (φ : Dual ℝ (LeftInvariantDerivation I G)) :
    ∃ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne, ∃ ψ : Dual ℝ 𝔞, ∀ X,
      φ (D.differential.cartanPProjection two_ne_zero.isUnit D.involutive_differential X) =
        ψ (D.orthogonalProjectionOnto h.le_cartanP (Ad (I := I) k X)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let Z := (D.form.toDual D.nondegenerate_form).symm φ
  have hZ (X) : D.form Z X = φ X := LinearMap.BilinForm.apply_toDual_symm_apply φ X
  let π := D.differential.cartanPProjection two_ne_zero.isUnit D.involutive_differential
  have hπ (X) : π X ∈ D.differential.cartanP := LieEquiv.cartanPProjection_mem_cartanP _ _ X
  obtain ⟨k, hk, hkZ⟩ := CartanInvolution.exists_Ad_mem h (hπ Z)
  refine ⟨k, hk,
    LinearMap.flip D.form (Ad (I := I) k (π Z)) ∘ₗ 𝔞.subtype, fun X ↦ ?_⟩
  have h₁ := D.form_orthogonalProjectionOnto h.le_cartanP (Ad (I := I) k X) ⟨_, hkZ⟩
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
        (SymmetricAlgebra.map ℝ (D.orthogonalProjectionOnto h𝔞 ∘ₗ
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
        (SymmetricAlgebra.map ℂ ((D.orthogonalProjectionOnto h𝔞 ∘ₗ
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

/-- **Integrality over the restrictions of the Lie invariants.** For an abelian subspace `𝔞` of `𝔭`,
the algebra `S(𝔞 ⊗ ℂ)` is integral over the image of the `𝔤 ⊗ ℂ`-invariant elements of `S(𝔤 ⊗ ℂ)`
under the map induced by the orthogonal projection `𝔤 → 𝔞`. Here `𝔤` is the Lie algebra of
left-invariant derivations. -/
theorem isIntegral_map_lieInvariants
    (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0) :
    Algebra.IsIntegral
      ((lieInvariants ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
        (ℂ ⊗[ℝ] LeftInvariantDerivation I G)).map
          (SymmetricAlgebra.map ℂ ((D.orthogonalProjectionOnto h𝔞).baseChange ℂ)))
      (SymmetricAlgebra ℂ (ℂ ⊗[ℝ] 𝔞)) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let J := (lieInvariants ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
    (ℂ ⊗[ℝ] LeftInvariantDerivation I G)).map
      (SymmetricAlgebra.map ℂ ((D.orthogonalProjectionOnto h𝔞).baseChange ℂ))
  have h := D.isIntegral_map_invariants_complexAd h𝔞 BoundarylessManifold.isInteriorPoint hab ⊥
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨p, hp, hpq⟩ := h.isIntegral q
  have hle : (Representation.symmetricAlgebraInvariants
        ((complexAd I G).comp (⊥ : Subgroup G).subtype) ⊓
        lieInvariants ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (ℂ ⊗[ℝ] GroupLieAlgebra I G)).map
        (SymmetricAlgebra.map ℂ ((D.orthogonalProjectionOnto h𝔞 ∘ₗ
          e.symm.toLinearEquiv.toLinearMap).baseChange ℂ)) ≤ J := by
    rintro _ ⟨x, hx, rfl⟩
    refine Subalgebra.mem_map.2 ⟨SymmetricAlgebra.map ℂ
      (e.symm.toLinearEquiv.toLinearMap.baseChange ℂ) x, ?_, ?_⟩
    · have he : (e.symm.baseChange ℂ).toLinearMap = e.symm.toLinearEquiv.toLinearMap.baseChange ℂ :=
        LinearMap.ext fun x ↦ e.symm.baseChange_apply ℂ x
      exact he ▸ (e.symm.baseChange ℂ).map_mem_lieInvariants_iff.2 hx.2
    · rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, ← LinearMap.baseChange_comp]
      rfl
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpq

/-- **The kernel of the projection onto `𝔞`.** Let `𝔞` be maximal abelian in `𝔭` and let `X₀ ∈ 𝔞`
be regular. A vector orthogonal to `𝔞` is the sum of an element of `𝔨` and of eigenvectors of
`ad X₀` with nonzero eigenvalues. -/
theorem mem_sup_iSup_eigenspace_ad_of_orthogonalProjectionOnto_eq_zero
    (h𝔞 : D.differential.IsMaximalAbelianInP 𝔞) {X₀ : 𝔞}
    (hX₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ X₀ ≠ 0) {Y : LeftInvariantDerivation I G}
    (hY : D.orthogonalProjectionOnto h𝔞.le_cartanP Y = 0) :
    Y ∈ D.differential.toLieHom.fixedSubalgebra.toSubmodule ⊔
      ⨆ (c : ℝ) (_ : c ≠ 0),
        End.eigenspace (LieAlgebra.ad ℝ _ (X₀ : LeftInvariantDerivation I G)) c := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let T := D.differential.toLieHom.fixedSubalgebra.toSubmodule ⊔ ⨆ (c : ℝ) (_ : c ≠ 0),
    End.eigenspace (LieAlgebra.ad ℝ _ (X₀ : LeftInvariantDerivation I G)) c
  have hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0 := fun _ hX _ hY ↦ h𝔞.lie_eq_zero hX hY
  have hT : T ≤ D.form.orthogonal 𝔞 := by
    refine sup_le (fun Z hZ A hA ↦ ?_) (iSup₂_le fun c hc Z hZ A hA ↦ ?_)
    · exact D.isSymm_form.isRefl _ _
        (D.form_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP hZ (h𝔞.le_cartanP hA))
    · have h := D.lieInvariant_form X₀ A Z
      rw [hab _ X₀.property _ hA, map_zero, LinearMap.zero_apply, zero_eq_neg,
        ← LieAlgebra.ad_apply ℝ, End.mem_eigenspace_iff.1 hZ, map_smul, smul_eq_zero] at h
      exact h.resolve_left hc
  have htop : 𝔞 ⊔ T = ⊤ := by
    refine top_unique ?_
    have hθ := D.isReductiveCartanInvolution_differential
    rw [← hθ.restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top h𝔞.le_cartanP hab]
    refine sup_le (fun Z hZ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
    · have h2 := D.differential.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit
        D.involutive_differential
      obtain ⟨K, hK, P, hP, rfl⟩ := Submodule.mem_sup.1
        (h2.sup_eq_top ▸ Submodule.mem_top : Z ∈ _)
      refine add_mem (Submodule.mem_sup_right (Submodule.mem_sup_left hK))
        (Submodule.mem_sup_left ?_)
      rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
      refine ⟨?_, hP⟩
      have hθ := LieEquiv.apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hZ
      have h2P : K + P - D.differential (K + P) = (2 : ℝ) • P := by
        rw [map_add, LieEquiv.mem_cartanP.1 hP,
          show D.differential K = K from LieHom.mem_fixedSubalgebra.1 hK, two_smul]
        abel
      rw [neg_zero] at hθ
      exact (Submodule.smul_mem_iff _ two_ne_zero).1 (h2P ▸ sub_mem hZ hθ)
    · exact (Submodule.restrictedRootSpace_le_eigenspace_ad X₀ μ).trans
        ((le_iSup₂ (f := fun (c : ℝ) (_ : c ≠ 0) ↦ End.eigenspace (LieAlgebra.ad ℝ _
          (X₀ : LeftInvariantDerivation I G)) c) (μ X₀) (hX₀ μ hμ)).trans
            (le_sup_right.trans le_sup_right))
  obtain ⟨A, hA, Z, hZ, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : Y ∈ 𝔞 ⊔ T)
  rw [map_add, (D.orthogonalProjectionOnto_apply_eq_zero_iff h𝔞.le_cartanP).2 (hT hZ), add_zero,
    D.orthogonalProjectionOnto_apply_coe h𝔞.le_cartanP ⟨A, hA⟩, Submodule.mk_eq_zero] at hY
  rwa [hY, zero_add]

/-- **Polynomials whose translates vanish on `𝔞` vanish on `𝔭`.** Let `𝔞` be maximal abelian in `𝔭`,
and let `K⁰` be the identity component of the fixed subgroup of the Cartan involution. If all the
translates of `p : S(𝔤 ⊗ ℂ)` by `K⁰` are killed by the map induced by the orthogonal projection
`𝔤 → 𝔞`, then `p` is killed by the map induced by the projection of `𝔤` onto `𝔭` along `𝔨`. This is
the polynomial form of `Ad(K⁰) 𝔞 = 𝔭`. -/
theorem map_cartanPProjection_eq_zero [IsTopologicalGroup G]
    (h : D.differential.IsMaximalAbelianInP 𝔞)
    {p : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hp : ∀ k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne,
      SymmetricAlgebra.map ℂ ((D.orthogonalProjectionOnto h.le_cartanP ∘ₗ
          (leftInvariantDerivationLieEquivGroupLieAlgebra
            h₁).symm.toLinearEquiv.toLinearMap).baseChange ℂ)
        (Representation.symmetricAlgebra (complexAd I G) k p) = 0) :
    SymmetricAlgebra.map ℂ
      (((leftInvariantDerivationLieEquivGroupLieAlgebra h₁).toLinearEquiv.conj
        (D.differential.cartanPProjection two_ne_zero.isUnit
          D.involutive_differential)).baseChange ℂ) p = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  refine map_baseChange_eq_zero ℂ (fun k : D.fixedSubgroup.ambientConnectedComponentOfOne ↦
    (D.orthogonalProjectionOnto h.le_cartanP ∘ₗ e.symm.toLinearEquiv.toLinearMap) ∘ₗ
      adjointRepresentation ℝ I G k) _ (fun q hq ↦ ?_) fun k ↦ ?_
  · refine map_eq_zero_of_forall_dual_comp_eq _ _ (fun φ ↦ ?_) hq
    obtain ⟨k, hk, ψ, hψ⟩ :=
      D.exists_dual_comp_cartanPProjection_eq h (φ ∘ₗ e.toLinearEquiv.toLinearMap)
    refine ⟨⟨k, hk⟩, ψ, LinearMap.ext fun x ↦ ?_⟩
    have hAd : e.symm (adjointRepresentation ℝ I G k x) = Ad (I := I) k (e.symm x) := by
      simp [e]
    simpa only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
      ← LieEquiv.toLinearEquiv_symm, LieEquiv.coe_toLinearEquiv, ← hAd] using hψ (e.symm x)
  · have hk := hp k k.property
    rw [Representation.symmetricAlgebra_apply] at hk
    rw [LinearMap.baseChange_comp, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply,
      ← Representation.baseChange_apply, ← complexAd_def]
    exact hk

end Tangent

end ReductiveCartanDatum

end TauCeti.Lie
