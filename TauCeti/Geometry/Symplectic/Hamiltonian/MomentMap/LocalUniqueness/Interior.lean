/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Symplectic toric manifolds are locally determined over the interior of the polytope

Let a commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act on two symplectic
manifolds `(M₁, σ₁)` and `(M₂, σ₂)`, preserving the forms, with moment maps `μ₁` and `μ₂`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and with `dim M₁ = dim M₂ = 2 dim G`. Let
`x₁ ∈ M₁` and `x₂ ∈ M₂` be points with `μ₁(x₁) = μ₂(x₂)` near which the actions are free. If `G`
is connected, then `x₁` and `x₂` have equivariantly symplectomorphic invariant neighbourhoods, by a
map intertwining the moment maps (`exists_partialDiffeomorph_of_eventually_stabilizer_eq_bot`). No
compactness is needed.

For symplectic toric manifolds, compact and connected with an effective action of a torus, the
action is free over the interior of the moment polytope. So two symplectic toric manifolds for the
same torus are equivariantly symplectomorphic near any two points over a common interior point of
their moment polytopes, compatibly with the moment maps
(`exists_partialDiffeomorph_of_mem_interior_convexHull_range`). This is the local model over the
open face of the polytope in the uniqueness half of Delzant's classification, in which such local
symplectomorphisms over the faces of the polytope are glued; the model at a vertex is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`.

The proof compares action–angle coordinates. Through each `x_j` passes a smooth isotropic local
section `s_j` of `μ_j` over an open set `U ∋ μ_j(x_j)` of `𝔤*`, through free points
(`exists_contMDiffOn_section_eval₂_mfderiv_eq_zero`). Its angle map
`Ψ_j(X, c) = exp X • s_j c` (`TauCeti.torusAngleMap`) pulls `σ_j` back to the canonical form
`ω₀((Y, b), (Y', b')) = b' Y - b Y'` of `𝔤 × 𝔤*`, the same for both manifolds, so it is a local
diffeomorphism. Two points of `𝔤 × U` have the same image under `Ψ_j` exactly when their actions
agree and their angles have the same exponential, again a condition independent of `j`. Hence
`Φ = Ψ₂ ∘ Ψ₁⁻¹` is a well-defined injective local diffeomorphism on the open set `Ψ₁(𝔤 × U)`
(`exists_partialDiffeomorph_comp_torusAngleMap_eq`). It pulls `σ₂` back to `σ₁`, since both are
`ω₀` in angle coordinates (`eval₂_mfderiv_of_comp_torusAngleMap_eq`), it is equivariant, since
translating the angle by `Z` acts by `exp Z` and the exponential of a connected commutative group
is onto, and it intertwines the moment maps, which are the action coordinate `c` on both sides.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_partialDiffeomorph_comp_torusAngleMap_eq`, `eval₂_mfderiv_of_comp_torusAngleMap_eq`:
  the angle maps of two isotropic sections through free points over the same open set of `𝔤*`
  differ by a symplectic partial diffeomorphism.
* `exists_partialDiffeomorph_of_eventually_stabilizer_eq_bot`: local uniqueness near points with
  free actions and equal moment values.
* `exists_partialDiffeomorph_of_mem_interior_convexHull_range`: local uniqueness of symplectic
  toric manifolds over a common interior point of their moment polytopes.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 18.4 and 28–29.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]

/-! ### Local uniqueness near free points -/

section Free

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  {σ₁ : SmoothTwoForm I₁ M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm I₂ M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! #### Comparing the angle maps of two sections -/

section AngleMaps

variable {U : Set (StrongDual ℝ E)} {s₁ : StrongDual ℝ E → M₁} {s₂ : StrongDual ℝ E → M₂}

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
/-- **Comparing two angle maps.** Let `s₁` and `s₂` be smooth isotropic sections of the moment
maps `μ₁` and `μ₂` over the same open set `U ⊆ 𝔤*`, through points with trivial stabilizers, on
manifolds of dimension `2 dim G`. Then there is a partial diffeomorphism `Φ` from the open set
`Ψ₁(𝔤 × U)` onto its image with `Φ ∘ Ψ₁ = Ψ₂` on `𝔤 × U`, for the angle maps
`Ψ_j(X, c) = exp X • s_j c`. For connected `G` this source is the orbit `G • s₁(U)`. -/
theorem exists_partialDiffeomorph_comp_torusAngleMap_eq [Nonempty M₁]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hU : IsOpen U)
    (hs₁ : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₁ ∞ s₁ U)
    (hμs₁ : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ₁ (s₁ c)) : StrongDual ℝ E) = c)
    (hfree₁ : ∀ c ∈ U, MulAction.stabilizer G (s₁ c) = ⊥)
    (hL₁ : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, σ₁.eval₂ (s₁ c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₁ s₁ c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₁ s₁ c b') = 0)
    (hs₂ : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₂ ∞ s₂ U)
    (hμs₂ : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ₂ (s₂ c)) : StrongDual ℝ E) = c)
    (hfree₂ : ∀ c ∈ U, MulAction.stabilizer G (s₂ c) = ⊥)
    (hL₂ : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, σ₂.eval₂ (s₂ c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₂ s₂ c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₂ s₂ c b') = 0) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, Φ.source = torusAngleMap I G s₁ '' (univ ×ˢ U) ∧
      ∀ p ∈ univ ×ˢ U, Φ (torusAngleMap I G s₁ p) = torusAngleMap I G s₂ p := by
  have hD : IsOpen (univ ×ˢ U : Set (E × StrongDual ℝ E)) := isOpen_univ.prod hU
  set Ψ₁ := torusAngleMap I G s₁
  set Ψ₂ := torusAngleMap I G s₂
  -- Both angle maps are local diffeomorphisms on `𝔤 × U`, identifying the same points.
  have hΨ₁ : IsLocalDiffeomorphOn 𝓘(ℝ, E × StrongDual ℝ E) I₁ ∞ Ψ₁ (univ ×ˢ U) :=
    fun ⟨⟨X, c⟩, _, hc⟩ ↦ h₁.isLocalDiffeomorphAt_torusAngleMap hdim₁ hU hs₁ hμs₁ hc (hL₁ c hc) X
  have hΨ₂ : IsLocalDiffeomorphOn 𝓘(ℝ, E × StrongDual ℝ E) I₂ ∞ Ψ₂ (univ ×ˢ U) :=
    fun ⟨⟨X, c⟩, _, hc⟩ ↦ h₂.isLocalDiffeomorphAt_torusAngleMap hdim₂ hU hs₂ hμs₂ hc (hL₂ c hc) X
  have hiff {p q : E × StrongDual ℝ E} (hp : p ∈ (univ ×ˢ U)) (hq : q ∈ (univ ×ˢ U)) :
      Ψ₁ p = Ψ₁ q ↔ Ψ₂ p = Ψ₂ q := by
    rw [h₁.torusAngleMap_eq_torusAngleMap_iff hμs₁ hfree₁ hp.2 hq.2,
      h₂.torusAngleMap_eq_torusAngleMap_iff hμs₂ hfree₂ hp.2 hq.2]
  -- The comparison map `Φ = Ψ₂ ∘ Ψ₁⁻¹` on the open set `W = Ψ₁(𝔤 × U)`.
  set Φf : M₁ → M₂ := fun y ↦ Ψ₂ (invFunOn Ψ₁ (univ ×ˢ U) y)
  have hΦΨ {p : E × StrongDual ℝ E} (hp : p ∈ (univ ×ˢ U)) : Φf (Ψ₁ p) = Ψ₂ p :=
    (hiff (invFunOn_mem ⟨p, hp, rfl⟩) hp).1 (invFunOn_eq ⟨p, hp, rfl⟩)
  have hΦloc : IsLocalDiffeomorphOn I₁ I₂ ∞ Φf (Ψ₁ '' (univ ×ˢ U)) := by
    rintro ⟨_, p, hp, rfl⟩
    exact IsLocalDiffeomorphAt.of_comp_right (f := Φf) (x := p)
      ((hΨ₂ ⟨p, hp⟩).congr_of_eventuallyEq
        (eventually_of_mem (hD.mem_nhds hp) fun q hq ↦ hΦΨ hq)) (hΨ₁ ⟨p, hp⟩)
  have hΦinj : InjOn Φf (Ψ₁ '' (univ ×ˢ U)) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hΦΨ hp, hΦΨ hq] at hpq
    exact (hiff hp hq).2 hpq
  have hW : IsOpen (Ψ₁ '' (univ ×ˢ U)) := hΨ₁.isLocalHomeomorphOn.isOpen_image hD
  exact ⟨hΦloc.partialDiffeomorphOfInjOn hW hΦinj,
    hΦloc.partialDiffeomorphOfInjOn_source hW hΦinj, fun p hp ↦
      (congrFun (hΦloc.coe_partialDiffeomorphOfInjOn hW hΦinj) _).trans (hΦΨ hp)⟩

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
/-- **Comparing two angle maps, symplectically.** If `Φ ∘ Ψ₁ = Ψ₂` on `𝔤 × U` for the angle maps of
two smooth isotropic sections over `U`, then `Φ` pulls `σ₂` back to `σ₁` at every point
`Ψ₁(X, c)` of its source: in angle coordinates both forms are the canonical form
`ω₀((Y, b), (Y', b')) = b' Y - b Y'` of `𝔤 × 𝔤*`. -/
theorem eval₂_mfderiv_of_comp_torusAngleMap_eq
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hU : IsOpen U)
    (hs₁ : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₁ ∞ s₁ U)
    (hμs₁ : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ₁ (s₁ c)) : StrongDual ℝ E) = c)
    (hL₁ : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, σ₁.eval₂ (s₁ c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₁ s₁ c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₁ s₁ c b') = 0)
    (hs₂ : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₂ ∞ s₂ U)
    (hμs₂ : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ₂ (s₂ c)) : StrongDual ℝ E) = c)
    (hL₂ : ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, σ₂.eval₂ (s₂ c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₂ s₂ c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I₂ s₂ c b') = 0)
    {Φ : M₁ → M₂} (hΦ : ∀ p ∈ univ ×ˢ U, Φ (torusAngleMap I G s₁ p) = torusAngleMap I G s₂ p)
    {X : E} {c : StrongDual ℝ E} (hc : c ∈ U)
    (hΦd : MDifferentiableAt I₁ I₂ Φ (torusAngleMap I G s₁ (X, c)))
    (v w : TangentSpace I₁ (torusAngleMap I G s₁ (X, c))) :
    σ₂.eval₂ (Φ (torusAngleMap I G s₁ (X, c)))
        (mfderiv I₁ I₂ Φ (torusAngleMap I G s₁ (X, c)) v)
        (mfderiv I₁ I₂ Φ (torusAngleMap I G s₁ (X, c)) w) =
      σ₁.eval₂ (torusAngleMap I G s₁ (X, c)) v w := by
  have hp : ((X, c) : E × StrongDual ℝ E) ∈ univ ×ˢ U := ⟨mem_univ _, hc⟩
  have hΨ₁ := h₁.isLocalDiffeomorphAt_torusAngleMap hdim₁ hU hs₁ hμs₁ hc (hL₁ c hc) X
  -- `dΦ ∘ dΨ₁ = dΨ₂` at `(X, c)`, and `dΨ₁` is onto.
  have hcomp (u : TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) (X, c)) :
      mfderiv I₁ I₂ Φ (torusAngleMap I G s₁ (X, c))
      (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I₁ (torusAngleMap I G s₁) (X, c) u) =
        mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I₂ (torusAngleMap I G s₂) (X, c) u := by
    have h := mfderiv_comp_apply (X, c) hΦd (hΨ₁.mdifferentiableAt (by simp)) u
    have hev : Φ ∘ torusAngleMap I G s₁ =ᶠ[𝓝 (X, c)] torusAngleMap I G s₂ :=
      eventually_of_mem ((isOpen_univ.prod hU).mem_nhds hp) fun q hq ↦ hΦ q hq
    rw [hev.mfderiv_eq] at h
    exact h.symm
  have hsurj :
      Surjective (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I₁ (torusAngleMap I G s₁) (X, c)) := by
    obtain ⟨e, he⟩ := hΨ₁.isInvertible_mfderiv (by simp)
    rw [← he]
    exact e.surjective
  obtain ⟨⟨Y, b⟩, hv⟩ := hsurj v
  obtain ⟨⟨Y', b'⟩, hw⟩ := hsurj w
  rw [← hv, ← hw, hcomp (Y, b), hcomp (Y', b'), hΦ _ hp]
  have e₁ := h₁.eval₂_mfderiv_torusAngleMap hU hs₁ hμs₁ hc X Y Y' b b'
  have e₂ := h₂.eval₂_mfderiv_torusAngleMap hU hs₂ hμs₂ hc X Y Y' b b'
  rw [hL₁ c hc] at e₁
  rw [hL₂ c hc] at e₂
  exact e₂.trans e₁.symm

omit [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂] in
/-- **The comparison of two angle maps is equivariant.** If `Φ ∘ Ψ₁ = Ψ₂` on `𝔤 × U` for the angle
maps of two maps `s₁`, `s₂` over `U`, and `G` is connected, then the set `Ψ₁(𝔤 × U)` is
`G`-invariant and `Φ (g • y) = g • Φ y` on it: every `g` is an exponential `exp Z`, which
translates the angles by `Z`. -/
theorem smul_mem_image_and_apply_smul_of_comp_torusAngleMap_eq [PreconnectedSpace G]
    {Φ : M₁ → M₂} (hΦ : ∀ p ∈ univ ×ˢ U, Φ (torusAngleMap I G s₁ p) = torusAngleMap I G s₂ p)
    (g : G) {X : E} {c : StrongDual ℝ E} (hc : c ∈ U) :
    g • torusAngleMap I G s₁ (X, c) ∈ torusAngleMap I G s₁ '' (univ ×ˢ U) ∧
      Φ (g • torusAngleMap I G s₁ (X, c)) = g • Φ (torusAngleMap I G s₁ (X, c)) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  obtain ⟨Z, hZ⟩ := mulInvariantExpAddMonoidHom_surjective (I := I) (G := G) (Additive.ofMul g)
  rw [mulInvariantExpAddMonoidHom_apply, Additive.ofMul.injective.eq_iff] at hZ
  subst hZ
  have hp' : (Z + X, c) ∈ univ ×ˢ U := ⟨mem_univ _, hc⟩
  rw [mulInvariantExp_smul_torusAngleMap, hΦ _ hp', hΦ _ ⟨mem_univ _, hc⟩]
  exact ⟨⟨_, hp', rfl⟩, (mulInvariantExp_smul_torusAngleMap s₂ Z X c).symm⟩

end AngleMaps

/-! #### Local uniqueness near free points -/

/-- **Free Hamiltonian torus actions of maximal rank are locally determined by the moment map.**
Let a connected commutative Lie group `G` act on two symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` of dimension `2 dim G`, preserving the forms, with moment maps `μ₁` and `μ₂`. Let
`x₁ ∈ M₁` and `x₂ ∈ M₂` be points with `μ₁(x₁) = μ₂(x₂)` near which the actions are free. Then
there is a partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `x₁` onto a
neighbourhood of `x₂` with `Φ x₁ = x₂` which is `G`-equivariant, pulls `σ₂` back to `σ₁` and
satisfies `μ₂ ∘ Φ = μ₁`. -/
theorem exists_partialDiffeomorph_of_eventually_stabilizer_eq_bot [PreconnectedSpace G]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂}
    (hx₁ : ∀ᶠ y in 𝓝 x₁, MulAction.stabilizer G y = ⊥)
    (hx₂ : ∀ᶠ y in 𝓝 x₂, MulAction.stabilizer G y = ⊥) (hμ : μ₁ x₁ = μ₂ x₂) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  -- Isotropic sections `s₁`, `s₂` through `x₁`, `x₂` over a common open set `U` of `𝔤*`.
  set a : StrongDual ℝ E := LinearMap.toContinuousLinearMap (μ₁ x₁)
  obtain ⟨U₁, hU₁, ha₁, s₁, hs₁x, hs₁, hμs₁, hfree₁, hL₁⟩ :=
    h₁.exists_contMDiffOn_section_eval₂_mfderiv_eq_zero hσ₁ hx₁
  obtain ⟨U₂, hU₂, ha₂, s₂, hs₂x, hs₂, hμs₂, hfree₂, hL₂⟩ :=
    h₂.exists_contMDiffOn_section_eval₂_mfderiv_eq_zero hσ₂ hx₂
  rw [← hμ] at ha₂ hs₂x
  have hU : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hs₁' : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₁ ∞ s₁ (U₁ ∩ U₂) := hs₁.mono inter_subset_left
  have hs₂' : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I₂ ∞ s₂ (U₁ ∩ U₂) := hs₂.mono inter_subset_right
  have hμs₁' (c) (hc : c ∈ U₁ ∩ U₂) := hμs₁ c hc.1
  have hμs₂' (c) (hc : c ∈ U₁ ∩ U₂) := hμs₂ c hc.2
  have hL₁' (c) (hc : c ∈ U₁ ∩ U₂) := hL₁ c hc.1
  have hL₂' (c) (hc : c ∈ U₁ ∩ U₂) := hL₂ c hc.2
  have : Nonempty M₁ := ⟨x₁⟩
  obtain ⟨Φ, hΦsrc, hΦ⟩ := h₁.exists_partialDiffeomorph_comp_torusAngleMap_eq hdim₁ h₂ hdim₂ hU
    hs₁' hμs₁' (fun c hc ↦ hfree₁ c hc.1) hL₁' hs₂' hμs₂' (fun c hc ↦ hfree₂ c hc.2) hL₂'
  have ha : ((0, a) : E × StrongDual ℝ E) ∈ univ ×ˢ (U₁ ∩ U₂) := ⟨mem_univ _, ha₁, ha₂⟩
  have hx₁ : torusAngleMap I G s₁ (0, a) = x₁ := (torusAngleMap_zero s₁ a).trans hs₁x
  refine ⟨Φ, ?_⟩
  rw [hΦsrc]
  refine ⟨⟨_, ha, hx₁⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hx₁, hΦ _ ha]
    exact (torusAngleMap_zero s₂ a).trans hs₂x
  · rintro g _ ⟨⟨X, c⟩, hp, rfl⟩
    exact smul_mem_image_and_apply_smul_of_comp_torusAngleMap_eq hΦ g hp.2
  · rintro _ ⟨⟨X, c⟩, hp, rfl⟩ v w
    refine h₁.eval₂_mfderiv_of_comp_torusAngleMap_eq hdim₁ h₂ hU hs₁' hμs₁' hL₁' hs₂' hμs₂'
      hL₂' hΦ hp.2 ?_ v w
    exact Φ.mdifferentiableAt (by simp) (hΦsrc ▸ ⟨_, hp, rfl⟩)
  · -- The moment maps are the action coordinate on both sides.
    rintro _ ⟨⟨X, c⟩, hp, rfl⟩
    rw [hΦ _ hp]
    refine LinearMap.toContinuousLinearMap.injective ?_
    simp only [torusAngleMap_apply, h₁.apply_smul_eq, h₂.apply_smul_eq]
    exact (hμs₂ c hp.2.2).trans (hμs₁ c hp.2.1).symm

end Free

/-! ### Local uniqueness over the interior of the moment polytope -/

variable [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Symplectic toric manifolds are locally determined over the interior of the moment
polytope.** Let a torus `G` act smoothly and effectively on two compact connected symplectic
manifolds `(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁`
and `μ₂`, and with `dim M₁ = dim M₂ = 2 dim G`. Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same image
`μ₁(x₁) = μ₂(x₂)` in the interior of both moment polytopes `conv μ₁(M₁)` and `conv μ₂(M₂)`. Then
there is a partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `x₁` onto a
neighbourhood of `x₂` with `Φ x₁ = x₂` which is `G`-equivariant, pulls `σ₂` back to `σ₁` and
satisfies `μ₂ ∘ Φ = μ₁`. -/
theorem exists_partialDiffeomorph_of_mem_interior_convexHull_range
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂}
    (hx₁ : (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E) ∈
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E))))
    (hx₂ : (LinearMap.toContinuousLinearMap (μ₂ x₂) : StrongDual ℝ E) ∈
      interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E))))
    (hμ : μ₁ x₁ = μ₂ x₂) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
        σ₂.eval₂ (Φ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x w) =
          σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x :=
  exists_partialDiffeomorph_of_eventually_stabilizer_eq_bot h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂
    (h₁.toIsMomentMap.eventually_stabilizer_eq_bot_of_mem_interior_convexHull_range hσ₁
      h₁.mpullback_smul hdim₁.le hx₁)
    (h₂.toIsMomentMap.eventually_stabilizer_eq_bot_of_mem_interior_convexHull_range hσ₂
      h₂.mpullback_smul hdim₂.le hx₂) hμ

end TauCeti.SmoothTwoForm.HamiltonianTorusData
