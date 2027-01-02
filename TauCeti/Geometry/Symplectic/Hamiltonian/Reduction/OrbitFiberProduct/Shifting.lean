/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.ReducedForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient

/-!
# The shifting theorem

Let a Lie group `G` act smoothly and properly by symplectomorphisms on a symplectic manifold
`(M, σ)`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c` be a regular value of `μ`
whose coadjoint stabilizer `G_c` acts freely on the level `μ⁻¹(c)`, and let `O = G ⧸ G_c` be the
coadjoint orbit of `c`, with its Kirillov–Kostant–Souriau form `ω_KKS` and orbit map
`ι_O [g] = Ad*_g c`.

The **shifting theorem** says that reducing `M` at `c` is the same as reducing `M × O⁻` at zero,
where `O⁻` is the orbit with the reversed form `-ω_KKS`. This file proves it for the
Marsden–Weinstein–Meyer reduced spaces of
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`.

Unless stated otherwise, the declarations named below are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `Ψ(x, o) = μ(x) - ι_O(o)` is a coadjoint-equivariant moment map of `σ ⊞ (-ω_KKS)` for the
  diagonal action of `G` on `M × O` (`prod_neg_coadjointOrbitForm`). Its zero level is the set
  of pairs with `μ(x) = ι_O(o)` (`mem_levelSubMulAction_prod_neg_coadjointOrbitForm`). On it the
  stabilizer of `(x, o)` is that of `x` (`stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap`), and
  `g • x = x'` implies `g • (x, o) = (x', o')` (`smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap`). If
  `G` preserves `σ`, it preserves `σ ⊞ (-ω_KKS)`
  (`TauCeti.SmoothTwoForm.mpullback_smul_prod_neg_coadjointOrbitForm`).
* The opposite sign `Ψ⁺(x, o) = μ(x) + ι_O(o)` is a coadjoint-equivariant moment map of
  `σ ⊞ ω_KKS` (`prod_coadjointOrbitForm`), whose zero level is the set of pairs with
  `μ(x) = -ι_O(o)` (`mem_levelSubMulAction_prod_coadjointOrbitForm`): it reduces `M` at the orbit
  of `-c`. When `c` is fixed by the coadjoint action, as for a commutative group, `O` is the point
  `c`, and the two zero levels are `μ⁻¹(c) × O` and `μ⁻¹(-c) × O`
  (`mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall`,
  `mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall`).
* Zero is a regular value of `Ψ` (`forall_differential_surjective_prod_neg_coadjointOrbitForm`),
  and the coadjoint stabilizer `G_0`, which is all of `G`, acts freely on `Ψ⁻¹(0)`
  (`isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm`, and
  `stabilizer_eq_bot_of_sub_orbitMap_eq_zero` for the stabilizers in `G`):
  if `k` fixes `(x, g G_c)`, then `g⁻¹ k g` lies in `G_c` and fixes the point `g⁻¹ • x` of
  `μ⁻¹(c)`. So the Marsden–Weinstein–Meyer theorem applies to `M × O⁻` at zero.
* The map `Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c`, `(x, g G_c) ↦ [g⁻¹ • x]`, is a surjective smooth submersion
  whose fibres are the orbits of `G_0`: on points it is the orbit projection of the orbit fibre
  product `W_O`, whose transverse fibre-product atlas agrees with the regular-level atlas of
  `Ψ⁻¹(0)`: the identity of points is a diffeomorphism `j : Ψ⁻¹(0) ≃ W_O`
  (`levelDiffeomorphOrbitFiberProduct`). It therefore descends to a diffeomorphism of reduced
  spaces

  `Φ : Ψ⁻¹(0) ⧸ G_0 ≃ μ⁻¹(c) ⧸ G_c`, `Φ [(x, g G_c)] = [g⁻¹ • x]`

  (`shiftingReducedSpaceDiffeomorph`), with inverse `[z] ↦ [(z, G_c)]`, and `Φ ∘ π₀ = q_W ∘ j`
  for the orbit projections `π₀` of `Ψ⁻¹(0)` and `q_W` of `W_O`
  (`shiftingReducedSpaceDiffeomorph_comp_quotientMk`).
* The map `q_W ∘ j : Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c` itself presents the reduction of `M × O⁻` at zero,
  without passing through the quotient `Ψ⁻¹(0) ⧸ G_0`: it is a submersion
  (`isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph`), surjective since `q_W` is
  (`orbitFiberProductProj_surjective`), whose fibres are the `G`-orbits
  (`orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul`), and for an action preserving `σ`
  it pulls a reduced form `η` of `M` at `c`, `π^* η = i^* σ`, back to the restriction of
  `σ ⊞ (-ω_KKS)` to `Ψ⁻¹(0)` (`mpullback_orbitFiberProductProj_comp_levelDiffeomorph`). These are
  the inputs that reduction in stages
  (`exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`) takes for the direct
  reduction of `M × O⁻` at zero. Applying it to `Ψ` would compare reduction of `M × O⁻` in stages
  with the reduction of `M` at `c`; that comparison is not proved here.
* `Φ` pulls the reduced form of `M` at `c` back to the reduced form of `M × O⁻` at zero
  (`mpullback_shiftingReducedSpaceDiffeomorph`):
  the section `z ↦ (z, G_c)` of `Ψ⁻¹(0)` over `μ⁻¹(c)` satisfies `Φ⁻¹ ∘ π = π₀ ∘ (z ↦ (z, G_c))`,
  and it pulls `σ ⊞ (-ω_KKS)` back to the restriction of `σ`, since its orbit component is
  constant. So `Φ` is a symplectomorphism between the two reduced spaces. This comparison needs
  neither closedness, nondegeneracy nor invariance of `σ`.
* Conversely, for an action preserving `σ`, `Φ` carries a reduced form `η` of `M` at `c` to a
  reduced form of `M × O⁻` at zero, `π₀^* (Φ^* η) = i₀^* (σ ⊞ (-ω_KKS))`
  (`mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph`), because `Φ ∘ π₀ = q_W ∘ j`.
  So the reduced form of `M` at `c` alone supplies the direct reduced form of `M × O⁻` at zero,
  without invoking the existence part of the Marsden–Weinstein–Meyer theorem for `M × O⁻`; this
  is the form that reduction in stages at zero
  (`NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`) takes
  for `Ψ`.

All Lie group structures on the stabilizers `G_c` and `G_0` are arbitrary, and the theorem holds
for every value `c`, whether or not it is fixed by the coadjoint action.

## Main results

Unless stated otherwise, the declarations are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `prod_neg_coadjointOrbitForm`: `Ψ` is a coadjoint-equivariant moment map on `M × O⁻`.
* `stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap`,
  `smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap`: stabilizers on `Ψ⁻¹(0)`, and the projection of
  `Ψ⁻¹(0)` to `M` is injective and equivariant.
* `TauCeti.SmoothTwoForm.mpullback_smul_prod_neg_coadjointOrbitForm`: if `g ∈ G` preserves `σ`, its
  diagonal action preserves `σ ⊞ (-ω_KKS)`.
* `prod_coadjointOrbitForm`, `mem_levelSubMulAction_prod_coadjointOrbitForm`: the moment map
  `μ + ι_O` of the opposite sign on `M × O` and its zero level.
* `mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall`,
  `mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall`: the two zero levels for a
  coadjoint-fixed value `c`, as for a commutative group.
* `forall_differential_surjective_prod_neg_coadjointOrbitForm`: zero is a regular value of `Ψ`.
* `isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm`: `G_0` acts freely on `Ψ⁻¹(0)`.
* `levelDiffeomorphOrbitFiberProduct`: the identity of points `j : Ψ⁻¹(0) ≃ W_O` is a
  diffeomorphism.
* `levelDiffeomorphShiftingLevel`: the identity of points is a diffeomorphism from `Ψ⁻¹(0)` to
  `TauCeti.ShiftingLevel`, the same zero level with `Ψ` read in a basis.
* `shiftingReducedSpaceDiffeomorph`, `shiftingReducedSpaceDiffeomorph_mk`,
  `shiftingReducedSpaceDiffeomorph_symm_mk`: the diffeomorphism of reduced spaces.
* `shiftingReducedSpaceDiffeomorph_comp_quotientMk`: `Φ ∘ π₀ = q_W ∘ j`.
* `stabilizer_eq_bot_of_sub_orbitMap_eq_zero`: `G` acts freely at the points of `Ψ⁻¹(0)`.
* `isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph`,
  `orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul`,
  `mpullback_orbitFiberProductProj_comp_levelDiffeomorph`: `q_W ∘ j` is a surjective submersion
  with the `G`-orbits as fibres, pulling a reduced form at `c` back to the restriction of
  `σ ⊞ (-ω_KKS)`.
* `mpullback_shiftingReducedSpaceDiffeomorph`: **the shifting theorem**, it is a symplectomorphism.
* `mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph`: for an action preserving `σ`,
  `Φ` carries a reduced form of `M` at `c` to a reduced form of `M × O⁻` at zero.

## References

* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000,
  Proposition 8.6 (the shifting trick).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.4 (the shifting trick for compact groups).
* J.-P. Ortega, T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and the shifting theorem).
* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages, for
  which the shifting construction presents the direct reduction at zero).
-/

public section

noncomputable section

open Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)

/-! ### The shifting moment map -/

section Level

include h in
variable (c) in
/-- **The shifting moment map.** For the diagonal action of `G` on `M × O`, where `O = G ⧸ G_c`
is the coadjoint orbit of `c`, the map `Ψ(x, o) = μ(x) - ι_O(o)` is a coadjoint-equivariant moment
map of the product form `σ ⊞ (-ω_KKS)`: the sum of `μ` and of the moment map `-ι_O` of the
reversed Kirillov–Kostant–Souriau form. -/
theorem prod_neg_coadjointOrbitForm :
    (σ.prod (-c.coadjointOrbitForm)).IsEquivariantMomentMap
      fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
        μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  simpa only [sub_eq_add_neg] using h.prod c.isEquivariantMomentMap_coadjointOrbitForm.neg

/-- **The zero level of the shifting moment map** consists of the pairs `(x, o)` of `M × O` with
`μ(x) = ι_O(o)`. -/
theorem mem_levelSubMulAction_prod_neg_coadjointOrbitForm
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ↔
      μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  rw [mem_levelSubMulAction, sub_eq_zero]

omit [I.Boundaryless] in
include h in
/-- **Stabilizers on the zero level of the shifting map.** A point `(x, o)` of `M × O` with
`μ(x) = ι_O(o)` has the stabilizer of `x`: an element fixing `x` fixes `μ(x) = ι_O(o)`, hence `o`,
since the orbit map `ι_O` is injective and equivariant. -/
theorem stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hp : μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2) :
    MulAction.stabilizer G p = MulAction.stabilizer G p.1 := by
  obtain ⟨x, o⟩ := p
  rw [TauCeti.MulAction.stabilizer_prod, inf_eq_left]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  refine (Lie.coadjointRepresentation ℝ I G).orbitMap_injective c ?_
  rw [Representation.orbitMap_smul, ← hp, ← h.apply_smul, hg]

omit [I.Boundaryless] in
include h in
/-- **The projection of the zero level of the shifting map to `M` is injective and equivariant.**
If `g • x = x'` for points `(x, o)` and `(x', o')` of `M × O` with `μ(x) = ι_O(o)` and
`μ(x') = ι_O(o')`, then `g • (x, o) = (x', o')`. For `g = 1` this says that a point of the zero
level is determined by its projection to `M`. -/
theorem smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap
    {p p' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hp : μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2)
    (hp' : μ p'.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p'.2) {g : G}
    (hg : g • p.1 = p'.1) : g • p = p' := by
  refine Prod.ext hg ((Lie.coadjointRepresentation ℝ I G).orbitMap_injective c ?_)
  rw [Prod.smul_snd, Representation.orbitMap_smul, ← hp, ← hp', ← h.apply_smul, hg]

omit [CompleteSpace E'] in
/-- **The diagonal action preserves the shifted form.** If `g ∈ G` preserves `σ`, then its
diagonal action on `M × O` preserves `σ ⊞ (-ω_KKS)`, since `G` acts on the coadjoint orbit `O` by
symplectomorphisms of the Kirillov–Kostant–Souriau form. -/
theorem _root_.TauCeti.SmoothTwoForm.mpullback_smul_prod_neg_coadjointOrbitForm {g : G}
    (hg : SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    SmoothForm.mpullback (fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) (σ.prod (-c.coadjointOrbitForm)) =
      σ.prod (-c.coadjointOrbitForm) := by
  -- The diagonal action of `g` is the product of its actions on the two factors.
  have hprod : (fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦ g • p) =
      Prod.map (g • ·) (g • ·) := rfl
  rw [SmoothForm.mpullback_congr _ ((ContMDiffSMul.contMDiff_const_smul (I := I) g).prodMap
      (ContMDiffSMul.contMDiff_const_smul (I := I) g)) hprod,
    mpullback_prodMap_prod (ContMDiffSMul.contMDiff_const_smul (I := I) g)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g), hg, map_neg,
    c.mpullback_smul_coadjointOrbitForm]

/-- **The section of the zero level of the shifting moment map**: for `x` in the level `μ⁻¹(c)`,
the pair `(x, G_c)` lies in `Ψ⁻¹(0)`, since `ι_O(G_c) = c = μ(x)`. -/
theorem prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm [FiniteDimensional ℝ E']
    (x : h.levelSubMulAction c) :
    ((x : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) ∈
      (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :=
  h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.2 ((h.apply_eq_orbitMap_iff (g := 1)).2
    (by simpa using h.mem_levelSubMulAction.1 x.property))

/-- **Zero is a regular value of the shifting moment map** `Ψ(x, o) = μ(x) - ι_O(o)` when `c` is a
regular value of `μ`. -/
theorem forall_differential_surjective_prod_neg_coadjointOrbitForm
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x)) :
    ∀ p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 = 0 →
        Function.Surjective ((h.prod_neg_coadjointOrbitForm c).differential p) := by
  intro p hp
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hreg₀ := isRegularValue_iff.1 (h.isRegularValue_sub_orbitMap hreg b) p
    (funext fun i ↦ by simp [← LinearMap.sub_apply, hp])
  rw [← (h.prod_neg_coadjointOrbitForm c).isRegularPoint_components_iff b, Basis.momentumMap_def]
  simpa only [LinearMap.sub_apply] using hreg₀

include h in
variable (c) in
/-- **The moment map of the opposite sign.** For the diagonal action of `G` on `M × O`, the map
`Ψ⁺(x, o) = μ(x) + ι_O(o)` is a coadjoint-equivariant moment map of `σ ⊞ ω_KKS`, with the
Kirillov–Kostant–Souriau form not reversed. Its zero level is `{(x, o) | μ(x) = -ι_O(o)}`
(`mem_levelSubMulAction_prod_coadjointOrbitForm`), so reducing it at zero reduces `M` at the
orbit of `-c`, not of `c`. -/
theorem prod_coadjointOrbitForm :
    (σ.prod c.coadjointOrbitForm).IsEquivariantMomentMap
      fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
        μ p.1 + (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 :=
  h.prod c.isEquivariantMomentMap_coadjointOrbitForm

/-- **The zero level of the moment map of the opposite sign** consists of the pairs `(x, o)` of
`M × O` with `μ(x) = -ι_O(o)`. -/
theorem mem_levelSubMulAction_prod_coadjointOrbitForm
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_coadjointOrbitForm c).levelSubMulAction 0 ↔
      μ p.1 = -(Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  rw [mem_levelSubMulAction, add_eq_zero_iff_eq_neg]

/-! When `c` is fixed by the coadjoint action, for instance when the coadjoint action is trivial,
as for a commutative group (`TauCeti.Lie.coadjointRepresentation_eq_one`), the coadjoint orbit `O`
of `c` is the single point `c` (`Representation.orbitMap_eq_self_of_forall`,
`Representation.subsingleton_quotient_stabilizer_of_forall`), so the shifting moment map is
`Ψ(x, o) = μ(x) - c` and its zero level is `μ⁻¹(c) × O`, while the zero level of
`Ψ⁺(x, o) = μ(x) + c` is `μ⁻¹(-c) × O`. -/

/-- **The zero level of the shifting moment map at a coadjoint-fixed value** `c`, for instance of a
commutative group, is `μ⁻¹(c) × O`, where the coadjoint orbit `O` of `c` is a point. -/
theorem mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ↔ μ p.1 = c := by
  rw [h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm,
    Representation.orbitMap_eq_self_of_forall hc]

/-- **The zero level of the moment map of the opposite sign at a coadjoint-fixed value** `c`, for
instance of a commutative group, is `μ⁻¹(-c) × O`, where the coadjoint orbit `O` of `c` is a
point. -/
theorem mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_coadjointOrbitForm c).levelSubMulAction 0 ↔ μ p.1 = -c := by
  rw [h.mem_levelSubMulAction_prod_coadjointOrbitForm,
    Representation.orbitMap_eq_self_of_forall hc]

end Level

/-! ### The reduced space of `M × O⁻` at zero -/

section Reduced

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [ProperSMul G M]
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  {n₀ : ℕ} (hn₀ : finrank ℝ (E' × Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) - finrank ℝ (GroupLieAlgebra I G) = n₀)
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  (d₀ : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F₀)
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ (GroupLieAlgebra I G))

omit [I'.Boundaryless] [ProperSMul G M] in
/-- **The coadjoint stabilizer of zero acts freely on the zero level of the shifting moment map**
when `G_c` acts freely on the level `μ⁻¹(c)`: the zero level is the orbit fibre product, on which
`G` acts freely (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_orbitFiberProduct`). -/
theorem isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
      ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) := by
  let _ := h.orbitFiberProductMulAction c (Module.finBasis ℝ (GroupLieAlgebra I G))
  have := h.isCancelSMul_orbitFiberProduct (c := c) (Module.finBasis ℝ (GroupLieAlgebra I G))
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun k p hk ↦ Subtype.ext ?_
  -- `k` fixes `p`, read as a point of the orbit fibre product.
  let q : OrbitFiberProduct μ c (Module.finBasis ℝ (GroupLieAlgebra I G)) :=
    ⟨p.val, (components_eq_orbitMap_iff_apply_eq _).2
      (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 p.property)⟩
  have hk' : (k : G) • p.val = p.val := congrArg Subtype.val hk
  exact IsCancelSMul.eq_one_of_smul (x := q)
    (Subtype.ext ((h.coe_smul_orbitFiberProduct _ (k : G) q).trans hk'))

omit [I'.Boundaryless] [ProperSMul G M] in
include h in
/-- **`G` acts freely on the zero level of the shifting moment map** `Ψ(x, o) = μ(x) - ι_O(o)`
when `G_c` acts freely on the level `μ⁻¹(c)`: the stabilizer in `G` of every point of `Ψ⁻¹(0)` is
trivial. This is the freeness hypothesis of the reduction of `M × O⁻` at zero, stated for `G`
itself rather than for the coadjoint stabilizer `G_0` of zero. -/
theorem stabilizer_eq_bot_of_sub_orbitMap_eq_zero
    (p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (hp : μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 = 0) :
    MulAction.stabilizer G p = ⊥ := by
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  -- The stabilizer in `G_0`, which acts freely on `Ψ⁻¹(0)`, is the stabilizer in `G`.
  exact ((h.prod_neg_coadjointOrbitForm c).stabilizer_levelSubMulAction_eq_bot_iff
    ⟨p, (h.prod_neg_coadjointOrbitForm c).mem_levelSubMulAction.2 hp⟩).1
    (IsCancelSMul.stabilizer_eq_bot _)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The zero level of the shifting moment map is the orbit fibre product.** The identity of
points is a diffeomorphism `j` from the regular-level atlas of the zero level `Ψ⁻¹(0)` of the
shifting moment map to the transverse fibre-product atlas of the orbit fibre product `W_O`, read in
a basis `b` of `𝔤`: both make the inclusion into `M × O` a smooth embedding. Composed with
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`, it
identifies `Ψ⁻¹(0)` with `TauCeti.ShiftingLevel`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphShiftingLevel`). -/
def levelDiffeomorphOrbitFiberProduct :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ≃ₘ⟮𝓘(ℝ, Fin n₀ → ℝ),
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ (Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)⟯
      OrbitFiberProduct μ c b :=
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := h.orbitFiberProductChartedSpace c hreg b
  (Diffeomorph.refl _ (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∞).subtypeOfIsSmoothEmbedding
    (s := ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :
      Set (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)))
    (t := {p | (fun i ↦ μ p.1 (b i)) =
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)})
    ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀)
    (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b) fun _ ↦
      h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.trans
        (components_eq_orbitMap_iff_apply_eq _).symm

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The identification of the zero level of the shifting moment map with the orbit fibre product
is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphOrbitFiberProduct
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe ..

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The inverse identification of the orbit fibre product with the zero level of the shifting
moment map is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphOrbitFiberProduct_symm
    (q : OrbitFiberProduct μ c b) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    ((h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).symm q :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = q.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_symm_apply_coe ..

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The two models of the zero level of the shifting moment map agree.** The identity of points
is a diffeomorphism from the regular-level atlas of the zero level `Ψ⁻¹(0)` of the moment map `Ψ`
of `M × O⁻` to the regular-fibre atlas of `TauCeti.ShiftingLevel`, with `Ψ` read in a basis `b`
of `𝔤`: it is
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct` followed by
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`. -/
def levelDiffeomorphShiftingLevel :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ≃ₘ⟮𝓘(ℝ, Fin n₀ → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (E' × Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)⟯
      ShiftingLevel μ c b :=
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := h.orbitFiberProductChartedSpace c hreg b
  letI := h.shiftingLevelChartedSpace c hreg b
  (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).trans
    (h.orbitFiberProductDiffeomorphShiftingLevel hreg b)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The identification of the two models of the zero level of the shifting moment map is the
identity of points. -/
@[simp]
theorem coe_levelDiffeomorphShiftingLevel
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    (h.levelDiffeomorphShiftingLevel hreg hn₀ b p :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact (h.coe_orbitFiberProductDiffeomorphShiftingLevel hreg b _).trans
    (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The inverse identification of `TauCeti.ShiftingLevel` with the zero level of the shifting
moment map is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphShiftingLevel_symm (q : ShiftingLevel μ c b) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    ((h.levelDiffeomorphShiftingLevel hreg hn₀ b).symm q :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = q.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact (h.coe_levelDiffeomorphOrbitFiberProduct_symm hreg hn₀ b _).trans
    (h.coe_orbitFiberProductDiffeomorphShiftingLevel_symm hreg b q)

/-- The map `Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c`, `(x, g G_c) ↦ [g⁻¹ • x]`, is a smooth submersion: it is the
orbit projection of the orbit fibre product read through the identification of points. -/
theorem isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    IsSubmersion 𝓘(ℝ, Fin n₀ → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞
      (h.orbitFiberProductProj c b ∘ h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b) := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  exact (h.isSubmersion_orbitFiberProductProj hreg hn d b).comp_diffeomorph
    (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b) (by simp)

/-- **The reduced form on the zero level of the shifting moment map.** With the hypotheses of the
Marsden–Weinstein–Meyer theorem at `c`, and for an action of `G` preserving `σ`, let `η` be a
reduced form of `μ⁻¹(c) ⧸ G_c`, `π^* η = i^* σ`. Then `η` pulls back along the map
`Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c`, `(x, g G_c) ↦ [g⁻¹ • x]`, to the restriction of the form
`σ ⊞ (-ω_KKS)` of `M × O⁻` to the zero level `Ψ⁻¹(0)` of the shifting moment map. So this map is
a presentation of the reduction of `M × O⁻` at zero, with reduced form `η`. Neither closedness nor
nondegeneracy of `σ` or `η` is needed. -/
theorem mpullback_orbitFiberProductProj_comp_levelDiffeomorph
    -- The basis is bound here rather than taken from the section: the unused section variable
    -- check searches the statement for each section variable without caching, and `κ`, its
    -- `Fintype` instance and `b` occur only deep in this statement, costing minutes for each.
    {κ : Type*} [Fintype κ] (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b).contMDiff
            η =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) := by
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitFiberProduct hreg b
  have := h.isManifold_orbitRelQuotient hreg hn d
  intro η hη
  have hval := ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
  -- The identification `j : Ψ⁻¹(0) ≃ W_O` is the identity of points, so it carries `pr_M` and
  -- `pr_O` on the orbit fibre product `W_O` to the two projections on `Ψ⁻¹(0)`.
  have hM : (fun p : OrbitFiberProduct μ c b ↦ p.val.1) ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b = Prod.fst ∘ Subtype.val :=
    funext fun p ↦ congrArg Prod.fst (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)
  have hO : (fun p : OrbitFiberProduct μ c b ↦ p.val.2) ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b = Prod.snd ∘ Subtype.val :=
    funext fun p ↦ congrArg Prod.snd (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)
  -- On `W_O` the form `η` pulls back to `pr_M^* σ - pr_O^* ω_KKS`.
  rw [← SmoothForm.mpullback_mpullback (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b)
      (h.orbitFiberProductProj c b) (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).contMDiff
      (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff η,
    (h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg hn d b hG η).1 hη,
    map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_fst.comp hval) hM,
    SmoothForm.mpullback_congr _ (contMDiff_snd.comp hval) hO]
  -- The product form is `pr₁^* σ + pr₂^* (-ω_KKS)`; it occurs in the type of the zero level, so it
  -- is unfolded with `simp` rather than `rw`.
  simp only [prod_def, map_add, map_neg, SmoothForm.mpullback_mpullback, sub_eq_add_neg]

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The fibres of `(x, g G_c) ↦ [g⁻¹ • x]` on the zero level of the shifting moment map are the
`G`-orbits**: two points of `Ψ⁻¹(0)` have the same image in `μ⁻¹(c) ⧸ G_c` exactly when some
element of `G` carries the second to the first in `M × O`. -/
theorem orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul
    (p p' : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) =
        h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p') ↔
      ∃ g : G, g • (p' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p := by
  rw [h.orbitFiberProductProj_eq_orbitFiberProductProj_iff, coe_levelDiffeomorphOrbitFiberProduct,
    coe_levelDiffeomorphOrbitFiberProduct]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k⁻¹, inv_smul_eq_iff.2 hk.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The fibres of `(x, g G_c) ↦ [g⁻¹ • x]` on the zero level of the shifting moment map are the
orbits of the coadjoint stabilizer `G_0`, which is all of `G`. -/
private theorem orbitFiberProductProj_levelDiffeomorph_eq_iff
    (p p' : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) =
        h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p') ↔
      ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer 0, k • p' = p := by
  rw [h.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, Representation.mem_stabilizer.2 (map_zero _)⟩, Subtype.ext hg⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

variable (c) in
/-- **The shifting diffeomorphism of reduced spaces.** With the hypotheses of the
Marsden–Weinstein–Meyer theorem at `c` (`G` acts properly on `M`, `c` is a regular value of the
coadjoint-equivariant moment map `μ`, and `G_c`, with the Lie group structure `d`, acts freely on
the level `μ⁻¹(c)`), and any Lie group structure `d₀` on the coadjoint stabilizer `G_0` of zero,
the map

`Φ : Ψ⁻¹(0) ⧸ G_0 ≃ μ⁻¹(c) ⧸ G_c`, `Φ [(x, g G_c)] = [g⁻¹ • x]`

(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_mk`) is a
diffeomorphism from the reduced space of `M × O⁻` at zero, for the shifting moment map
`Ψ(x, o) = μ(x) - ι_O(o)`, onto the reduced space of `M` at `c`. Its inverse sends `[z]` to the
orbit of `(z, G_c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_symm_mk`). -/
def shiftingReducedSpaceDiffeomorph :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
        ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace F₀ (Fin n₀ → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))⟯
      MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  -- `(x, g G_c) ↦ [g⁻¹ • x]` is a surjective submersion out of `Ψ⁻¹(0)` whose fibres are the
  -- `G_0`-orbits.
  (h.prod_neg_coadjointOrbitForm c).diffeomorphOfOrbitSubmersion 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    (h.orbitFiberProductProj c _ ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ (Module.finBasis ℝ (GroupLieAlgebra I G)))
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ _)
    ((h.orbitFiberProductProj_surjective _).comp
      (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ _).surjective)
    (h.orbitFiberProductProj_levelDiffeomorph_eq_iff hreg hn₀ _)

/-- **The shifting diffeomorphism on a point of the zero level**: `Φ [p] = q_W (j p)`, where `j`
identifies `Ψ⁻¹(0)` with the orbit fibre product `W_O`, read in any basis `b` of `𝔤`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`), and
`q_W (x, g G_c) = [g⁻¹ • x]` is the orbit projection of the orbit fibre product. -/
theorem shiftingReducedSpaceDiffeomorph_quotientMk
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀ (Quotient.mk _ p) =
      h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitFiberProductChartedSpace c hreg (Module.finBasis ℝ (GroupLieAlgebra I G))
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  -- By definition `Φ` is induced by `q_W ∘ j` in the basis `Module.finBasis`, and in every basis
  -- `q_W (j p)` is `[g⁻¹ • x]` for `p = (x, g G_c)`.
  refine (congrFun ((h.prod_neg_coadjointOrbitForm c).diffeomorphOfOrbitSubmersion_comp_mk
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀ _
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ _)
    ((h.orbitFiberProductProj_surjective _).comp
      (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ _).surjective)
    (h.orbitFiberProductProj_levelDiffeomorph_eq_iff hreg hn₀
      (Module.finBasis ℝ (GroupLieAlgebra I G)))) p).trans ?_
  have hfin := h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀
    (Module.finBasis ℝ (GroupLieAlgebra I G)) p
  have hb := h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p
  rw [Function.comp_apply,
    h.orbitFiberProductProj_eq _ _ ((QuotientGroup.out_eq' _).trans (congrArg Prod.snd hfin).symm),
    h.orbitFiberProductProj_eq _ _ ((QuotientGroup.out_eq' _).trans (congrArg Prod.snd hb).symm)]
  exact congrArg _ (Subtype.ext (congrArg (fun y ↦ (p.val.2.out)⁻¹ • y.1) (hfin.trans hb.symm)))

/-- **The shifting diffeomorphism on the zero level**: `Φ ∘ π₀ = q_W ∘ j`, where `π₀` is the orbit
projection of `Ψ⁻¹(0)`, `j` identifies `Ψ⁻¹(0)` with the orbit fibre product `W_O`, read in any
basis `b` of `𝔤` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`),
and `q_W (x, g G_c) = [g⁻¹ • x]` is the orbit projection of the orbit fibre product. -/
theorem shiftingReducedSpaceDiffeomorph_comp_quotientMk :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ⇑(h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀) ∘ Quotient.mk _ =
      h.orbitFiberProductProj c b ∘ h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b :=
  funext (h.shiftingReducedSpaceDiffeomorph_quotientMk hreg hn d hn₀ d₀ b)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The map `Ψ⁻¹(0) → μ⁻¹(c) ⧸ G_c` on an explicit point**: `q_W (j (x, g G_c)) = [g⁻¹ • x]`,
where `j` identifies `Ψ⁻¹(0)` with the orbit fibre product `W_O`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`). -/
@[simp]
theorem orbitFiberProductProj_levelDiffeomorphOrbitFiberProduct_mk (x : M) (g : G)
    (hx : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∈
        (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b ⟨_, hx⟩) =
      Quotient.mk _ ⟨g⁻¹ • x, h.mem_levelSubMulAction.2 (h.apply_eq_orbitMap_iff.1
        (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 hx))⟩ := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  rw [h.orbitFiberProductProj_eq _ _
      (congrArg Prod.snd (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ _ ⟨_, hx⟩)).symm]
  exact congrArg _ (Subtype.ext (by simp))

/-- **The formula for the shifting diffeomorphism**: `Φ [(x, g G_c)] = [g⁻¹ • x]`. -/
@[simp]
theorem shiftingReducedSpaceDiffeomorph_mk (x : M) (g : G)
    (hx : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∈
        (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀ (Quotient.mk _ ⟨_, hx⟩) =
      Quotient.mk _ ⟨g⁻¹ • x, h.mem_levelSubMulAction.2 (h.apply_eq_orbitMap_iff.1
        (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 hx))⟩ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitFiberProductChartedSpace c hreg (Module.finBasis ℝ (GroupLieAlgebra I G))
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  rw [h.shiftingReducedSpaceDiffeomorph_quotientMk hreg hn d hn₀ d₀
      (Module.finBasis ℝ (GroupLieAlgebra I G)),
    orbitFiberProductProj_levelDiffeomorphOrbitFiberProduct_mk]

/-- **The inverse of the shifting diffeomorphism** sends the orbit `[z]` of a point `z` of the
level `μ⁻¹(c)` to the orbit of `(z, G_c)`. -/
@[simp]
theorem shiftingReducedSpaceDiffeomorph_symm_mk (z : h.levelSubMulAction c) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm (Quotient.mk _ z) =
      Quotient.mk _ ⟨_, h.prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm z⟩ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  -- `Φ [(z, G_c)] = [1⁻¹ • z] = [z]` (`shiftingReducedSpaceDiffeomorph_mk`).
  refine Eq.trans ?_ ((h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm_apply_apply _)
  rw [shiftingReducedSpaceDiffeomorph_mk]
  exact congrArg _ (congrArg _ (Subtype.ext (by simp)))

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- Along the section `z ↦ (z, G_c)` of the zero level of the shifting map over the level
`μ⁻¹(c)`, the form `σ ⊞ (-ω_KKS)` of `M × O` pulls back to the restriction of `σ`, since the second
component of the section is constant. -/
private theorem mpullback_prodMk_one_prod_neg_coadjointOrbitForm :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    SmoothForm.mpullback
        (fun z : h.levelSubMulAction c ↦
          ((z : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)))
        ((h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff.prodMk contMDiff_const)
        (σ.prod (-c.coadjointOrbitForm)) =
      SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
        σ := by
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  rw [mpullback_prod]
  -- The first summand is the right-hand side: `Prod.fst ∘ (fun z ↦ (↑z, 1))` is `Subtype.val` by
  -- unfolding `Function.comp` and `Prod.fst`, so it remains to kill the second summand.
  refine add_eq_left.2 (Subtype.ext ?_)
  rw [SmoothForm.coe_mpullback]
  exact mpullback_const two_ne_zero _ _

/-- **The shifting theorem.** Let a Lie group `G` act smoothly and properly on `(M, σ)` with
coadjoint-equivariant moment map `μ`, let `c` be a regular value of `μ` at which `G_c` acts freely
on the level, and let `O = G ⧸ G_c` be the coadjoint orbit of `c`, with its
Kirillov–Kostant–Souriau form `ω_KKS`. Reduction of `M` at `c` is reduction at zero of
`M × O⁻ = (M × O, σ ⊞ (-ω_KKS))`, for the shifting moment map `Ψ(x, o) = μ(x) - ι_O(o)`: the
diffeomorphism `[(x, g G_c)] ↦ [g⁻¹ • x]` of reduced spaces
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph`) pulls a reduced
form `η` of `μ⁻¹(c) ⧸ G_c`, characterized by `π^* η = i^* σ`, back to the reduced form `η₀` of
`Ψ⁻¹(0) ⧸ G`, characterized by `π₀^* η₀ = i₀^* (σ ⊞ (-ω_KKS))`. In particular the
Marsden–Weinstein–Meyer reduced spaces of `M` at `c` and of `M × O⁻` at zero are symplectomorphic.
Neither closedness nor nondegeneracy of `σ`, nor invariance of `σ`, is needed for this
comparison. -/
theorem mpullback_shiftingReducedSpaceDiffeomorph :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    ∀ (η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
      (η₀ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₀ (Fin n₀ → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
          ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0))),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            ((h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
                d₀).contMDiff η₀ =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) →
        SmoothForm.mpullback _ (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).contMDiff η =
          η₀ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  intro η η₀ hη hη₀
  have hπ := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  have hπ₀ := (h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have hi := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hi₀ := (h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  -- The section `j z = (z, G_c)` of the zero level over the level `μ⁻¹(c)`; by the inverse
  -- formula, `Φ⁻¹ ∘ π = π₀ ∘ j`.
  let j : h.levelSubMulAction c → (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :=
    fun z ↦ ⟨_, h.prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm z⟩
  have hj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n₀ → ℝ) ∞ j :=
    hi₀.contMDiff_iff_comp.2 (hi.contMDiff.prodMk contMDiff_const)
  have hΦj : ⇑(h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm ∘ Quotient.mk _ =
      Quotient.mk _ ∘ j :=
    funext (h.shiftingReducedSpaceDiffeomorph_symm_mk hreg hn d hn₀ d₀)
  -- So `Φ⁻¹` carries `η₀` to `η`: `j` carries the restricted form of `M × O⁻` to that of `M`, and
  -- `Φ⁻¹ ∘ π = π₀ ∘ j`.
  have hsymm :=
    SmoothForm.mpullback_eq_of_mpullback_eq hi.contMDiff hπ.contMDiff hi₀.contMDiff hπ₀.contMDiff
      hη hη₀ Quotient.mk_surjective (hπ.surjective_mfderiv (by simp)) hj
      ((SmoothForm.mpullback_mpullback _ _ _ _ _).trans
        (h.mpullback_prodMk_one_prod_neg_coadjointOrbitForm hreg hn))
      (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm.contMDiff hΦj
  rw [← hsymm, SmoothForm.mpullback_mpullback_symm]

/-- **The shifting diffeomorphism carries reduced forms at `c` to reduced forms at zero.** With
the hypotheses of the Marsden–Weinstein–Meyer theorem at `c`, and for an action of `G` preserving
`σ`, let `η` be a reduced form of `μ⁻¹(c) ⧸ G_c`, `π^* η = i^* σ`. Then its pullback `Φ^* η` along
the shifting diffeomorphism `Φ : Ψ⁻¹(0) ⧸ G_0 ≃ μ⁻¹(c) ⧸ G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph`) is a reduced
form of `M × O⁻` at zero: `π₀^* (Φ^* η) = i₀^* (σ ⊞ (-ω_KKS))`. Neither closedness nor
nondegeneracy of `σ` or `η` is needed. -/
theorem mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            ((h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
                d₀).contMDiff
            (SmoothForm.mpullback _
              (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).contMDiff η) =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  intro η hη
  let b₀ := Module.finBasis ℝ (GroupLieAlgebra I G)
  let _ := h.orbitFiberProductChartedSpace c hreg b₀
  -- `Φ ∘ π₀ = q_W ∘ j`, and `q_W ∘ j` pulls `η` back to the restriction of `σ ⊞ (-ω_KKS)`.
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b₀).contMDiff
    (h.shiftingReducedSpaceDiffeomorph_comp_quotientMk hreg hn d hn₀ d₀ b₀)]
  exact h.mpullback_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b₀ hG η hη

end Reduced

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
