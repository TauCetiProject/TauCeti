/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import TauCeti.Geometry.Symplectic.Manifold.Invariants
import TauCeti.Geometry.Symplectic.WeightDecomposition
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Stabilizers of a symplectic toric manifold are subtori

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. This file proves that the
stabilizer `G_x` of every point is the image of the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`
under the exponential map
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`). In particular it
is connected (`TauCeti.SmoothTwoForm.IsMomentMap.isConnected_stabilizer`): the stabilizers of a
symplectic toric manifold are subtori of `G`. Consequently an equivariant map `φ` into `M` whose
differential at `y` is injective, such as a symplectic map, has `G_y = G_{φ y}`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_of_map_smul`): both are the exponential of the
same isotropy algebra. The case `𝔤_x = 0` is the freeness of the action at
locally free points (`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_isotropy_eq_bot`).

The argument is linear algebra on `T_x M`, where `n = dim G`, `2n = dim M` and `k = dim 𝔤_x`.

* **Weights.** The compact commutative group `G_x` acts on `(T_x M, σ_x)` by the differentials
  `ρ(g) = dg_x`. By the weight decomposition
  (`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq`) there are a Darboux basis
  `(q₁, p₁, …, qₙ, pₙ)` and continuous characters `χⱼ : G_x → S¹` such that `ρ(g)` rotates each
  plane `span(qⱼ, pⱼ)` by `χⱼ(g)`. The action is effective and `G_x` is compact, so an element of
  `G_x` with `dg_x = 1` is `1` (`TauCeti.eq_one_of_mfderiv_eq_id`): an element of `G_x` is
  determined by its characters `χⱼ(g)`.
* **At most `k` weights are nontrivial.** Let `s` be the set of indices `j` with `χⱼ ≠ 1`. The orbit
  tangent space `W = 𝔤 · x` has dimension `n - k`, is isotropic, and is fixed by `G_x`, since `G`
  is commutative. A fixed vector has no component in the planes `span(qⱼ, pⱼ)`, `j ∈ s`, so these
  planes lie in the symplectic complement `W^σ` and meet `W` only in `0`. Counting dimensions in
  `W ⊕ ⨁_{j ∈ s} span(qⱼ, pⱼ) ⊆ W^σ` gives `(n - k) + 2 |s| ≤ 2n - (n - k)`, that is `|s| ≤ k`
  (`TauCeti.SymplecticForm.IsDarbouxBasis.finrank_add_card_le`).
* **Real weights.** The exponential of the commutative group `G` is a continuous homomorphism, and
  it maps `𝔤_x` into `G_x`. So `ξ ↦ χⱼ(exp ξ)` is a continuous unitary character of the vector
  space `𝔤_x`, hence `χⱼ(exp ξ) = e^{i ℓⱼ(ξ)}` for a linear functional `ℓⱼ` on `𝔤_x`
  (`ContinuousMonoidHom.exists_linearMap_apply_mulInvariantExp_eq`).
* **Surjectivity.** The map `ξ ↦ (ℓⱼ(ξ))_{j ∈ s}` from `𝔤_x` to `ℝ^s` is injective: if all `ℓⱼ(ξ)`
  vanish, every `exp (t ξ)` has trivial characters, so it is `1`, and `ξ = 0`. As `|s| ≤ k`, it is
  a linear isomorphism. Given `g ∈ G_x`, choose `ξ ∈ 𝔤_x` with `e^{i ℓⱼ(ξ)} = χⱼ(g)` for `j ∈ s`;
  then `exp ξ` and `g` have the same characters, so `exp ξ = g`.

This is the subtorus part of the face and isotropy dictionary of a symplectic toric manifold.

## Main results

* `TauCeti.eq_of_forall_apply_eq_of_tangentRepresentation`: under an effective action, elements
  of `G_x` with the same characters in a weight decomposition of `T_x M` are equal.

The remaining declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `card_le_finrank_isotropy`: in a weight decomposition of `(T_x M, σ_x)` for `G_x`, at most
  `dim 𝔤_x` characters are nontrivial.
* `exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer`: every element of `G_x` is `exp ξ`
  for some `ξ ∈ 𝔤_x`.
* `coe_stabilizer_eq_image_mulInvariantExp`: `G_x = exp(𝔤_x)`.
* `isConnected_stabilizer`: the stabilizers of a symplectic toric manifold are connected.
* `stabilizer_eq_of_map_smul`: an equivariant map with injective differential at `y` into a
  symplectic toric manifold does not change the stabilizer of `y`.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The weights of the isotropy representation -/

section Toric

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E] [CompactSpace M] in
include I in
/-- **Elements of the stabilizer are determined by their weights.** Let a compact group act smoothly
and effectively on a connected manifold, and let the differentials `dg_x` of the stabilizer of `x`
rotate every plane `span(qⱼ, pⱼ)` of a basis of `T_x M` by a character `χⱼ`. Two elements of the
stabilizer with the same characters are equal. -/
theorem eq_of_forall_apply_eq_of_tangentRepresentation [FaithfulSMul G M] [SigmaCompactSpace M]
    {x : M} (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ E'} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (hrot : ∀ g k, (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 0)) =
      (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
      (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 1)) =
        -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1))
    {g g' : MulAction.stabilizer G x} (h : ∀ k, χ k g = χ k g') : g = g' := by
  -- The two elements have the same differential at `x`.
  let T : MulAction.stabilizer G x → E' →L[ℝ] E' := fun g ↦ tangentRepresentation hd g
  have key : (T g : E' →ₗ[ℝ] E') = T g' := b.ext fun ⟨k, i⟩ ↦ by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact ((hrot g k).1.trans (by rw [h k])).trans (hrot g' k).1.symm
    · exact ((hrot g k).2.trans (by rw [h k])).trans (hrot g' k).2.symm
  have hρ : tangentRepresentation hd g = tangentRepresentation hd g' :=
    ContinuousLinearMap.coe_injective key
  -- So `g'⁻¹ g` fixes `x` with derivative the identity, and it is `1`.
  have h1 : tangentRepresentation hd (g'⁻¹ * g) = 1 := by
    rw [map_mul, hρ, ← map_mul, inv_mul_cancel, map_one]
  rw [tangentRepresentation_apply, ContinuousLinearMap.one_def] at h1
  have := eq_one_of_mfderiv_eq_id I' I (p := x) (g'⁻¹ * g).property h1
  exact (inv_mul_eq_one.1 (Subtype.ext this)).symm

namespace SmoothTwoForm

namespace IsMomentMap

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
/-- **At most `dim 𝔤_x` weights are nontrivial.** On a symplectic toric manifold, let the
differentials `dg_x` of the stabilizer of `x` rotate every plane `span(qⱼ, pⱼ)` of a Darboux basis
of `(T_x M, σ_x)` by a character `χⱼ`. If every `χⱼ`, `j ∈ s`, is nontrivial, then
`|s| ≤ dim 𝔤_x`. -/
theorem card_le_finrank_isotropy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ E'} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (hb : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis b)
    (hrot : ∀ g k, (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 0)) =
      (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
      (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 1)) =
        -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1))
    {s : Finset (Fin n)} (hs : ∀ k ∈ s, ∃ g, (χ k g : ℂ) ≠ 1) :
    s.card ≤ finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  set a := InfinitesimalAction.fundamental I G I' M with ha
  -- The orbit tangent space `W` is isotropic and fixed by the stabilizer.
  have hW := h.isIsotropic_orbitTangent hσ.isNondegenerate
    (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) (x := x)
  have hWf (g : MulAction.stabilizer G x) (w : E') (hw : w ∈ a.orbitTangent x) :
      (tangentRepresentation hd g : E' →L[ℝ] E') w = w := by
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hw
    simp only [ha, InfinitesimalAction.fundamental_apply,
      tangentRepresentation_fundamentalVectorField, Lie.adjointContinuousLinearMap_eq_id,
      ContinuousLinearMap.id_apply]
  have hcard := hb.finrank_add_card_le (fun g ↦ (tangentRepresentation hd g : E' →L[ℝ] E'))
    (fun k g ↦ χ k g) hrot (W := a.orbitTangent x) hW hWf hs
  -- `dim W = dim G - dim 𝔤_x` and `dim M ≤ 2 dim G`.
  have hW' := a.finrank_orbitTangent_add_finrank_isotropy x
  rw [finrank_tangentSpace (I := I) (1 : G)] at hW'
  have hn := finrank_eq_card_basis b
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hn
  omega

omit [CompactSpace M] in
include I in
/-- **Elements of the stabilizer are exponentials, given the weight count.** Let the differentials
`dg_x` of the stabilizer of `x` rotate every plane `span(qⱼ, pⱼ)` of a basis of `T_x M` by a
character `χⱼ`, let the characters `χⱼ`, `j ∉ s`, be trivial, and let `|s| ≤ dim 𝔤_x`. Then every
element of the stabilizer is `exp ξ` for some `ξ ∈ 𝔤_x`. -/
private theorem exists_mulInvariantExp_eq_of_card_le [CompleteSpace E] [CompleteSpace E']
    [FaithfulSMul G M] [SigmaCompactSpace M] {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ E'} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (hrot : ∀ g k, (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 0)) =
      (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
      (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 1)) =
        -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1))
    {s : Finset (Fin n)} (hs : ∀ k ∉ s, ∀ g, χ k g = 1)
    (hcard : s.card ≤ finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x))
    (g : MulAction.stabilizer G x) :
    ∃ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, mulInvariantExp ξ = g := by
  -- The real weights `ℓⱼ` on `𝔤_x`, a linear subspace of the model space `E` of `𝔤`.
  let S : Submodule ℝ E := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  have hS (ξ : E) (hξ : ξ ∈ S) : mulInvariantExp (I := I) (ξ : GroupLieAlgebra I G) ∈
      MulAction.stabilizer G x := by
    have h := mulInvariantExp_smul_mem_stabilizer (I := I) (I' := I') ⟨ξ, hξ⟩ 1
    rwa [one_smul] at h
  choose ℓ hℓ using fun k ↦ (χ k).exists_linearMap_apply_mulInvariantExp_eq hS
  let α : S →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun k ↦ ℓ k
  -- `α` is injective: if all `ℓⱼ(ξ)`, `j ∈ s`, vanish, every `exp (t ξ)` has trivial weights.
  have hinj : Function.Injective α := by
    refine (injective_iff_map_eq_zero α).2 fun ξ hξ ↦ Subtype.ext ?_
    refine forall_mulInvariantExp_smul_eq_one_iff (I := I) (G := G).1 fun t ↦ congrArg Subtype.val
      (eq_of_forall_apply_eq_of_tangentRepresentation (I := I) hd hrot
        (g := ⟨_, hS _ (t • ξ).property⟩) (g' := 1) fun k ↦ ?_)
    rw [map_one]
    by_cases hk : k ∈ s
    · rw [hℓ, map_smul, show ℓ k ξ = 0 from congrFun hξ ⟨k, hk⟩, smul_zero, Circle.exp_zero]
    · exact hs k hk _
  -- So `α` is a linear isomorphism `𝔤_x ≃ ℝ^s`; choose `ξ` with `e^{i ℓⱼ(ξ)} = χⱼ(g)`.
  have hsurj : Function.Surjective α := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact le_antisymm hle hcard)).1
        hinj
  obtain ⟨ξ, hξ⟩ := hsurj fun k ↦ Complex.arg (χ k g)
  refine ⟨(ξ : E), ξ.property, congrArg Subtype.val
    (eq_of_forall_apply_eq_of_tangentRepresentation (I := I) hd hrot
      (g := ⟨_, hS ξ ξ.property⟩) (g' := g) fun k ↦ ?_)⟩
  by_cases hk : k ∈ s
  · rw [hℓ, show ℓ k ξ = Complex.arg (χ k g) from congrFun hξ ⟨k, hk⟩, Circle.exp_arg]
  · rw [hs k hk, hs k hk]

/-! ### Stabilizers are subtori -/

/-- **Stabilizers of a symplectic toric manifold are exponentials of isotropy algebras.** Let a
compact commutative Lie group `G` act smoothly and effectively on a compact connected symplectic
manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with
`dim M ≤ 2 dim G`. Every element `g` of the stabilizer of `x` is `exp ξ` for some `ξ` in the
isotropy algebra `𝔤_x`. -/
theorem exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {g : G} (hg : g ∈ MulAction.stabilizer G x) :
    ∃ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, mulInvariantExp ξ = g := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.1
    (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact
  have hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  -- The weight decomposition of the isotropy representation of `G_x` on `(T_x M, σ_x)`.
  let ωx : SymplecticForm E' := hσ.isNondegenerate.symplecticFormAt x
  obtain ⟨n, b, χ, hb, hrot⟩ := SymplecticForm.exists_isDarbouxBasis_forall_apply_eq ωx
    (tangentRepresentation hd) (continuous_tangentRepresentation I hd) fun g u v ↦
      hσ.isNondegenerate.symplecticFormAt_tangentRepresentation (fun g _ ↦ hG g) hd g u v
  -- At most `dim 𝔤_x` of the weights are nontrivial.
  set s : Finset (Fin n) := Finset.univ.filter fun k ↦ ∃ g, (χ k g : ℂ) ≠ 1
  have hs (k : Fin n) (hk : k ∉ s) (g : MulAction.stabilizer G x) : χ k g = 1 :=
    Circle.ext (not_not.1 fun hne ↦ hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hne⟩))
  have hcard := card_le_finrank_isotropy h hσ hdim hd hb hrot (s := s)
    fun k hk ↦ (Finset.mem_filter.1 hk).2
  exact exists_mulInvariantExp_eq_of_card_le hd hrot hs hcard ⟨g, hg⟩

/-- **Stabilizers of a symplectic toric manifold are subtori.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer of `x` is
the image of the isotropy algebra `𝔤_x` under the exponential map. -/
theorem coe_stabilizer_eq_image_mulInvariantExp [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp ''
        ((InfinitesimalAction.fundamental I G I' M).isotropy x : Set (GroupLieAlgebra I G)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  ext g
  refine ⟨fun hg ↦ h.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ hG hdim hg, ?_⟩
  rintro ⟨ξ, hξ, rfl⟩
  simpa using mulInvariantExp_smul_mem_stabilizer ⟨ξ, hξ⟩ 1

/-- **Stabilizers of a symplectic toric manifold are connected.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer of every
point is connected. -/
theorem isConnected_stabilizer [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    IsConnected (MulAction.stabilizer G x : Set G) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x]
  -- The isotropy algebra is a linear subspace of `𝔤`, which is the model space `E`.
  let S : Submodule ℝ E := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  exact (S.convex.isConnected ⟨0, S.zero_mem⟩).image _
    contMDiff_mulInvariantExp.continuous.continuousOn

/-- **Equivariant immersions into a symplectic toric manifold preserve stabilizers.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Let
`φ : X → M` be a `G`-equivariant map from a manifold with a smooth `G`-action, differentiable at
`y` with injective differential there, such as a symplectic map out of a nondegenerate form. Then
`y` and `φ y` have the same stabilizer. -/
theorem stabilizer_eq_of_map_smul [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {F HX : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX}
    [J.Boundaryless] {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X]
    [T2Space X] [MulAction G X] [ContMDiffSMul I J ∞ G X] {φ : X → M} {y : X}
    (hφ : MDifferentiableAt J I' φ y) (hφy : ∀ g : G, φ (g • y) = g • φ y)
    (hinj : Function.Injective (mfderiv J I' φ y)) :
    MulAction.stabilizer G y = MulAction.stabilizer G (φ y) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [MulAction.mem_stabilizer_iff] at hg ⊢
    rw [← hφy, hg]
  -- An element of the stabilizer of `φ y` is `exp ξ` with `ξ_M(φ y) = 0`, so `ξ_X(y) = 0`.
  obtain ⟨ξ, hξ, rfl⟩ := h.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ hG hdim hg
  rw [← isotropy_fundamental_eq_of_map_smul hφ hφy hinj] at hξ
  simpa using mulInvariantExp_smul_mem_stabilizer ⟨ξ, hξ⟩ 1

end IsMomentMap

end SmoothTwoForm

end Toric

end TauCeti
