/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.CompletedDifferential
public import TauCeti.RingTheory.Poisson.CompletedCotangent

/-!
# The Lie–Rinehart identities for continuous differentials of the center

Let `π : A → B` be a deformation of topological algebras with parameter `h`, and let `c` be a
continuous homomorphism from the coordinate algebra `F` of the `ι`-tuples of Laurent series to the
center of `B`. Lifts `x p` to `A` of the images `c q_p` of the coordinates, which tend to zero as
the pole order of `p` grows, attach to a continuous differential `ξ = ∑ f_p dq_p` of `F` the
derivation `D_ξ = ∑ c (f_p) δ_(x p)` of `B`. Its class `θ ξ` in the continuous outer derivations
does not depend on the lifts (`AlgHom.completedDifferentialToOuterDerivation_eq`).

The deformation defines a Poisson bracket on the center of `B`. Suppose that `c` carries a jointly
continuous Poisson bracket `ρ` on `F` to it. Then the continuous differentials of `F` form a
Lie–Rinehart algebra (`TauCeti.PoissonBracket.CompletedCotangent`), and this file proves that `θ` is
a morphism of Lie–Rinehart algebras: it is compatible with the actions on `F` and on the center, and
`θ [ξ, η] = [θ ξ, θ η]`.

**The inner correction.** The outer derivations need not be separated, so the last identity does not
follow by continuity from the case of finite sums. We prove an identity of derivations,

`[D_ξ, D_η] = D_[ξ, η] + ad β`, `β = ∑_p c (f_p) * ∑_q c (g_q) * b p q`,

for `ξ = ∑ f_p dq_p` and `η = ∑ g_q dq_q`, with elements `b p q` of `B` which depend only on the
lifts. For two coordinates the correction appears since the commutator `[x p, x q]` is `h` times a
lift of `c {q_p, q_q}`, which is in general not the ordered lift
`TauCeti.LaurentCoordinateAlgebra.orderedLift` which represents the differential of `{q_p, q_q}`.
The difference is `h * b p q`. It tends to zero as the pole orders of `p` and `q` grow, and also if
only one of them does, and this makes the series for `β` converge. For these statements `A` is
complete and Hausdorff with a topology defined by left ideals, so that the ordered lift exists.

## Main definitions

* `AlgHom.completedDifferentialToOuterDerivationHom`: the morphism `θ` of Lie–Rinehart algebras.

## Main results

* `AlgHom.restrictCenter_completedDifferentialToDerivation`: `D_ξ` acts on the center by the
  Hamiltonian derivation of `ξ`.
* `AlgHom.exists_lie_completedDifferentialToDerivation_eq_add`: the inner correction of the bracket.
* `AlgHom.completedDifferentialToOuterDerivationHom_completedD`,
  `AlgHom.completedDifferentialToOuterDerivationHom_toCompleted`: the values of `θ` at `df` and
  at finite sums `∑ f dg`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, Lemma 7.4.1 and Theorem 7.4.2, for the completed enveloping algebra at the
  critical level.
-/

public section

namespace AlgHom

open Filter TauCeti TauCeti.LaurentCoordinateAlgebra Topology
open TauCeti.LaurentCoordinateAlgebra.CompletedDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [UniformSpace A]
  [IsTopologicalRing A] [Ring B] [Algebra k B] [UniformSpace B]
  [IsUniformAddGroup B] [SeparatelyContinuousMul B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B] [ContinuousConstSMul k B]
  (π : A →ₐ[k] B) (h : A) (hcentral : h ∈ Subalgebra.center k A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hopen : IsOpenQuotientMap π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
  {x : ι × ℤ → (Subalgebra.center k B).comap π} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
  (hxc : ∀ p, π (x p) = c (coord p.1 p.2))
  {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
  (hρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
    ρ y.1 y.2)
  (hcρ : PoissonBracket.IsPoissonHom ρ
    (centerPoissonBracket π h hopen.surjective hcentral hregular hkernel) c)

local notation "δc" => centerContinuousDividedDerivation π h (IsOpenQuotientMap.surjective hopen)
  hcentral hregular hkernel (continuous_centerDividedDerivation π h hcentral hregular hkernel
    (IsOpenQuotientMap.isQuotientMap hopen) hind)

local notation "D" =>
  completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc

local notation "θ" =>
  completedDifferentialToOuterDerivation π h hcentral hregular hkernel hopen hind c hc

include hxc hcρ in
/-- **The anchor in terms of the Hamiltonian map**: the derivation attached to a continuous
differential `ξ` acts on the center by the Hamiltonian derivation of `ξ`. -/
theorem restrictCenter_completedDifferentialToDerivation (ξ : CompletedDifferential ι k)
    (f : LaurentCoordinateAlgebra ι k) :
    derivationLieAlgebra.restrictCenter k B (D hx ξ : derivationLieAlgebra k B) (c f) =
      c (ρ.completedSharp hρ ξ f) := by
  have h₁ := hasSum_restrictCenter_completedDifferentialToOuterDerivation π h hcentral hregular
    hkernel hopen hind c hc hx hxc ξ (c f)
  rw [completedDifferentialToOuterDerivation_apply,
    ContinuousOuterDerivation.restrictCenter_mkQ] at h₁
  refine h₁.unique (((ρ.hasSum_completedSharp_apply hρ ξ f).map c hc).congr_fun fun p ↦ ?_)
  simp [hcρ.map_apply, centerPoissonBracket_apply]

include hcρ in
omit [IsTopologicalRing A] [IsUniformAddGroup B] [SeparatelyContinuousMul B] [IsLinearTopology B B]
  [CompleteSpace B] [T2Space B] [ContinuousConstSMul k B] in
/-- If `y` and `z` lift `c f` and `c g`, and their commutator is `h * a`, then `a` lifts
`c {f, g}`. -/
private theorem map_eq_apply_of_commutator_eq {f g : LaurentCoordinateAlgebra ι k}
    {y : (Subalgebra.center k B).comap π} {z a : A} (hy : π y = c f) (hz : π z = c g)
    (ha : h * a = y * z - z * y) : π a = c (ρ f g) := by
  have hy' : π.subalgebraComap (Subalgebra.center k B) y = c f :=
    Subtype.ext ((subalgebraComap_coe_apply π _ _).trans hy)
  rw [hcρ.map_apply, centerPoissonBracket_apply, ← hy', ← restrictCenter_centerDividedDerivation,
    derivationLieAlgebra.coe_restrictCenter_apply, ← hz,
    centerDividedDerivation_apply_of_commutator_eq π h hopen.surjective hcentral hregular hkernel
      y ha]

include hxc hcρ in
/-- A correction `β` for the bracket of `ξ` and `η` gives the correction `c f * β` for the bracket
of `ξ` and `f η`. -/
private theorem lie_smul_eq_add {ξ η : CompletedDifferential ι k} {β : B}
    (hβ : ⁅D hx ξ, D hx η⁆ =
      D hx (ρ.completedKoszulBracket hρ ξ η) + continuousInnerDerivation k β)
    (f : LaurentCoordinateAlgebra ι k) :
    ⁅D hx ξ, D hx (f • η)⁆ =
      D hx (ρ.completedKoszulBracket hρ ξ (f • η)) + continuousInnerDerivation k (c f * β) := by
  rw [PoissonBracket.completedKoszulBracket_smul_right, map_add, map_smulₛₗ, map_smulₛₗ,
    map_smulₛₗ, continuousDerivationLieAlgebra.lie_center_smul, hβ, RingHom.coe_coe, smul_add,
    restrictCenter_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc
      hx hxc hρ hcρ, continuousDerivationLieAlgebra.center_smul_innerDerivation]
  abel

/-- A correction `β` for the bracket of `ξ` and `η` gives the correction `-β` for the bracket of
`η` and `ξ`. -/
private theorem lie_swap_eq_add {ξ η : CompletedDifferential ι k} {β : B}
    (hβ : ⁅D hx ξ, D hx η⁆ =
      D hx (ρ.completedKoszulBracket hρ ξ η) + continuousInnerDerivation k β) :
    ⁅D hx η, D hx ξ⁆ =
      D hx (ρ.completedKoszulBracket hρ η ξ) + continuousInnerDerivation k (-β) := by
  rw [← lie_skew, hβ, ← ρ.completedKoszulBracket_skew hρ η ξ, map_neg, map_neg, neg_add]

include hxc hcρ in
/-- The bracket of the derivation attached to the differential of a coordinate `q_p` with the
derivation attached to `η`, if corrections `b q` for the brackets with all the coordinates `q_q` are
given and tend to zero. -/
private theorem lie_d_coord_eq_add {p : ι × ℤ} {b : ι × ℤ → B}
    (hb₀ : Tendsto b (comap Prod.snd atBot) (𝓝 0))
    (hb : ∀ q : ι × ℤ, ⁅δc (x p), δc (x q)⁆ =
      D hx (d ι k (ρ (coord p.1 p.2) (coord q.1 q.2))) + continuousInnerDerivation k (b q))
    (η : CompletedDifferential ι k) :
    ⁅D hx (d ι k (coord p.1 p.2)), D hx η⁆ =
      D hx (ρ.completedKoszulBracket hρ (d ι k (coord p.1 p.2)) η) +
        continuousInnerDerivation k (centerLift c hc b hb₀ η) := by
  have hD := continuous_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c
    hc hx
  induction η using CompletedDifferential.inductionOn with
  | isClosed =>
    exact isClosed_eq ((continuousDerivationLieAlgebra.continuous_const_lie _).comp hD)
      ((hD.comp ((ρ.continuous_completedKoszulBracket hρ).comp (.prodMk_right _))).add
        (continuous_continuousInnerDerivation.comp (continuous_centerLift c hc hb₀)))
  | zero => simp
  | d_coord i j =>
    rw [completedDifferentialToDerivation_d_coord, completedDifferentialToDerivation_d_coord,
      PoissonBracket.completedKoszulBracket_d_d, centerLift_d_coord]
    exact hb (i, j)
  | smul f η ih =>
    rw [lie_smul_eq_add π h hcentral hregular hkernel hopen hind c hc hx hxc hρ hcρ ih f,
      map_smulₛₗ (centerLift c hc b hb₀), smul_eq_mul]
    simp
  | add η η' ih ih' =>
    simp only [map_add, lie_add, ih, ih']
    abel

include hind in
omit [Algebra k A] in
/-- Convergence of the corrections: let `h * a` be the commutator of `y` and `z`, and let `h * b` be
the difference of `a` and `r`. If `y`, `z` and `r` converge, and the commutator of the limits of `y`
and `z` is `h` times the limit of `r`, then `b` tends to zero. -/
private theorem tendsto_zero_of_mul_eq_sub {T : Type*} {l : Filter T} {y z a b r : T → A}
    {y₀ z₀ r₀ : A} (ha : ∀ t, h * a t = y t * z t - z t * y t) (hb : ∀ t, h * b t = a t - r t)
    (hy : Tendsto y l (𝓝 y₀)) (hz : Tendsto z l (𝓝 z₀)) (hr : Tendsto r l (𝓝 r₀))
    (h₀ : y₀ * z₀ - z₀ * y₀ = h * r₀) : Tendsto b l (𝓝 0) := by
  -- multiplication by `h` is inducing, so `a` tends to `r₀`, and then `b` tends to zero
  have ha₀ : Tendsto a l (𝓝 r₀) := by
    rw [hind.tendsto_nhds_iff, ← h₀]
    exact ((hy.mul hz).sub (hz.mul hy)).congr fun t ↦ (ha t).symm
  rw [hind.tendsto_nhds_iff, mul_zero, ← sub_self r₀]
  exact (ha₀.sub hr).congr fun t ↦ (hb t).symm

variable [IsUniformAddGroup A] [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

include hxc in
/-- The bracket of the derivations attached to the lifts `x p` and `x q` of two coordinates: if the
commutator of the lifts is `h * a`, and `h * b` is the difference of `a` and the ordered lift of
`{q_p, q_q}`, then the correction is `π b`. -/
private theorem lie_eq_add_of_mul_eq [LinearOrder ι]
    (hx' : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0)) {p q : ι × ℤ} {a b : A}
    (ha : h * a = x p * x q - x q * x p)
    (hb : h * b = a - orderedLift _ hx' (ρ (coord p.1 p.2) (coord q.1 q.2))) :
    ⁅δc (x p), δc (x q)⁆ = D hx (d ι k (ρ (coord p.1 p.2) (coord q.1 q.2))) +
      continuousInnerDerivation k (π b) := by
  have hcomap (z : LaurentCoordinateAlgebra ι k) :
      orderedLift _ hx' z ∈ (Subalgebra.center k B).comap π :=
    (Subalgebra.mem_comap _ _ _).2
      (map_orderedLift_eq_center π hopen c hc hx hxc z ▸ (c z).property)
  have hac := map_mem_center_of_mul_eq_commutator π h hopen.surjective hcentral hregular hkernel
    (x p) (x q) a ((Subalgebra.mem_comap _ _ _).1 (x p).property)
    ((Subalgebra.mem_comap _ _ _).1 (x q).property) ha
  rw [completedDifferentialToDerivation_d π h hcentral hregular hkernel hopen hind c hc hx hxc _
    (w := ⟨_, hcomap _⟩) rfl]
  refine Subtype.ext ?_
  simp only [LieSubalgebra.coe_bracket, AddMemClass.coe_add,
    coe_centerContinuousDividedDerivation, coe_continuousInnerDerivation]
  rw [lie_centerDividedDerivation π h hopen.surjective hcentral hregular hkernel
    (q := ⟨a, (Subalgebra.mem_comap _ _ _).2 hac⟩) ha]
  exact centerDividedDerivation_eq_add_innerDerivation π h hopen.surjective hcentral hregular
    hkernel (by simp [hb])

include hregular hkernel hopen hc hxc hρ hcρ in
/-- **The corrections for two coordinates.** For lifts `x p` of `c q_p` the commutator of `x p` and
`x q` is `h` times a lift of `c {q_p, q_q}`, which differs from the ordered lift by a multiple
`h * b p q`. The elements `b p q` tend to zero when the pole orders of both coordinates grow, and
when one coordinate is fixed and the pole order of the other grows. -/
private theorem exists_coordCorrection [LinearOrder ι] :
    ∃ b : ι × ℤ → ι × ℤ → A,
      (∀ p q, ⁅δc (x p), δc (x q)⁆ =
        D hx (d ι k (ρ (coord p.1 p.2) (coord q.1 q.2))) +
          continuousInnerDerivation k (π (b p q))) ∧
      Tendsto (fun y : (ι × ℤ) × (ι × ℤ) ↦ b y.2 y.1)
        (comap Prod.snd atBot ×ˢ comap Prod.snd atBot) (𝓝 0) ∧
      (∀ p, Tendsto (b p) (comap Prod.snd atBot) (𝓝 0)) ∧
      ∀ q, Tendsto (b · q) (comap Prod.snd atBot) (𝓝 0) := by
  have hx' : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0) :=
    (continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx
  have hs (z : LaurentCoordinateAlgebra ι k) : π (orderedLift _ hx' z) = c z :=
    map_orderedLift_eq_center π hopen c hc hx hxc z
  have hr : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      orderedLift _ hx' (ρ y.1 y.2) :=
    (orderedLift _ hx').continuous.comp hρ
  -- the commutators divided by `h`, and their values
  choose a ha using fun p q ↦
    exists_mul_eq_commutator_of_map_mem_center π h hkernel ((Subalgebra.mem_comap _ _ _).1
      (x p).property) (x q : A)
  have hπa (p q : ι × ℤ) : π (a p q) = c (ρ (coord p.1 p.2) (coord q.1 q.2)) :=
    map_eq_apply_of_commutator_eq π h hcentral hregular hkernel hopen c hcρ (hxc p) (hxc q)
      (ha p q)
  choose b hb using fun p q ↦
    hkernel (a p q - orderedLift _ hx' (ρ (coord p.1 p.2) (coord q.1 q.2)))
      (by rw [map_sub, hπa, hs, sub_self])
  refine ⟨b, fun p q ↦ lie_eq_add_of_mul_eq π h hcentral hregular hkernel hopen hind c hc hx hxc
    hx' (ha p q) (hb p q), ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · exact tendsto_zero_of_mul_eq_sub h hind (fun _ ↦ ha _ _) (fun _ ↦ hb _ _)
      (hx'.comp tendsto_snd) (hx'.comp tendsto_fst) ((hr.tendsto (0, 0)).comp
        ((tendsto_coord.comp tendsto_snd).prodMk_nhds (tendsto_coord.comp tendsto_fst))) (by simp)
  · exact tendsto_zero_of_mul_eq_sub h hind (ha p) (hb p) tendsto_const_nhds hx'
      ((hr.tendsto (_, 0)).comp (tendsto_const_nhds.prodMk_nhds tendsto_coord)) (by simp)
  · exact tendsto_zero_of_mul_eq_sub h hind (ha · q) (hb · q) hx' tendsto_const_nhds
      ((hr.tendsto (0, _)).comp (tendsto_coord.prodMk_nhds tendsto_const_nhds)) (by simp)

include hxc hcρ in
/-- **The bracket of the derivations attached to continuous differentials.** Let `D_ξ` be the
derivation attached to `ξ = ∑ f_p dq_p` by the lifts `x p` of the central elements `c q_p`, and
suppose that `c` carries the Poisson bracket `ρ` of the coordinate algebra to the bracket on the
center defined by the deformation. There are elements `b p q` of `B`, the corrections for the pairs
of coordinates, such that for all `ξ = ∑ f_p dq_p` and `η = ∑ g_q dq_q` the iterated series
`β = ∑_p c (f_p) * ∑_q c (g_q) * b p q` converges in `B`, and `[D_ξ, D_η] = D_[ξ, η] + ad β`. -/
theorem exists_lie_completedDifferentialToDerivation_eq_add :
    ∃ b : ι × ℤ → ι × ℤ → B, ∀ ξ η : CompletedDifferential ι k, ∃ (β' : ι × ℤ → B) (β : B),
      (∀ p, HasSum (fun q ↦ (c (coeff q η) : B) * b p q) (β' p)) ∧
      HasSum (fun p ↦ (c (coeff p ξ) : B) * β' p) β ∧
      ⁅D hx ξ, D hx η⁆ =
        D hx (ρ.completedKoszulBracket hρ ξ η) + continuousInnerDerivation k β := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨b, hb, hunif, hleft, hright⟩ := exists_coordCorrection π h hcentral hregular hkernel hopen
    hind c hc hx hxc hρ hcρ
  have hπ₀ : Tendsto π (𝓝 0) (𝓝 0) := hopen.continuous.tendsto' 0 0 (map_zero π)
  have hπb (p : ι × ℤ) : Tendsto (fun q ↦ π (b p q)) (comap Prod.snd atBot) (𝓝 0) :=
    hπ₀.comp (hleft p)
  -- the inner sums tend to zero, so the outer sum converges
  have hinner (η : CompletedDifferential ι k) :
      Tendsto (fun p ↦ centerLift c hc _ (hπb p) η) (comap Prod.snd atBot) (𝓝 0) := by
    have h₀ : Tendsto (fun _ : ι × ℤ ↦ (0 : B)) (comap Prod.snd atBot) (𝓝 0) := tendsto_const_nhds
    have hlim := (tendsto_centerLift c hc h₀ hπb (hπ₀.comp hunif)
      (fun q ↦ hπ₀.comp (hright q)) η).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hzero : centerLift c hc _ h₀ η = 0 :=
      (hasSum_centerLift c hc h₀ η).unique (by simp)
    rwa [hzero] at hlim
  refine ⟨fun p q ↦ π (b p q), fun ξ η ↦ ⟨_, _, fun p ↦ hasSum_centerLift c hc (hπb p) η,
    hasSum_centerLift c hc (hinner η) ξ, ?_⟩⟩
  have hD := continuous_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c
    hc hx
  have hK := ρ.continuous_completedKoszulBracket hρ
  induction ξ using CompletedDifferential.inductionOn with
  | isClosed =>
    simp only [← lie_skew (D hx _) (D hx η)]
    exact isClosed_eq ((continuousDerivationLieAlgebra.continuous_const_lie _).comp hD).neg
      ((hD.comp (hK.comp (.prodMk_left _))).add
        (continuous_continuousInnerDerivation.comp (continuous_centerLift c hc (hinner η))))
  | zero => simp
  | d_coord i j =>
    rw [centerLift_d_coord]
    exact lie_d_coord_eq_add π h hcentral hregular hkernel hopen hind c hc hx hxc hρ hcρ
      (hπb (i, j)) (fun q ↦ hb (i, j) q) η
  | smul f ξ ih =>
    have h₁ := lie_swap_eq_add π h hcentral hregular hkernel hopen hind c hc hx hρ
      (lie_smul_eq_add π h hcentral hregular hkernel hopen hind c hc hx hxc hρ hcρ
        (lie_swap_eq_add π h hcentral hregular hkernel hopen hind c hc hx hρ ih) f)
    rw [h₁, map_smulₛₗ (centerLift c hc _ (hinner η)), mul_neg, neg_neg, smul_eq_mul]
    simp
  | add ξ ξ' ih ih' =>
    simp only [map_add, add_lie, LinearMap.add_apply, ih, ih']
    abel

/-- **The morphism `θ` from continuous differentials of the center to outer derivations**, as a
morphism of Lie–Rinehart algebras over the chart `c` of the center. Its underlying map is
`AlgHom.completedDifferentialToOuterDerivation`. -/
noncomputable def completedDifferentialToOuterDerivationHom :
    LieRinehartAlgebra.Hom c (ρ.CompletedCotangent hρ) (ContinuousOuterDerivation k B) where
  toFun y := θ hx ((ρ.ofCompletedDifferential hρ).symm y)
  map_add' y z := by rw [map_add, map_add]
  map_smul' r y := by
    rw [← algebraMap_smul (LaurentCoordinateAlgebra ι k) r y, map_smul, map_smulₛₗ,
      RingHom.id_apply, RingHom.coe_coe, AlgHom.commutes, algebraMap_smul]
  map_lie' {y z} := by
    obtain ⟨_, hb⟩ := exists_lie_completedDifferentialToDerivation_eq_add π h hcentral hregular
      hkernel hopen hind c hc hx hxc hρ hcρ
    obtain ⟨_, β, -, -, hβ⟩ := hb ((ρ.ofCompletedDifferential hρ).symm y)
      ((ρ.ofCompletedDifferential hρ).symm z)
    simp only [completedDifferentialToOuterDerivation_apply]
    rw [← LieHom.map_lie, PoissonBracket.ofCompletedDifferential_symm_lie]
    exact ContinuousOuterDerivation.mkQ_eq_mkQ_iff.2 ⟨β, hβ⟩
  map_smul_apply' f y := by
    exact (congrArg (θ hx) (map_smul _ f y)).trans (map_smulₛₗ (θ hx) f _)
  apply_lie' f y := by
    rw [LieHom.coe_mk, ContinuousOuterDerivation.lie_center_apply,
      completedDifferentialToOuterDerivation_apply, ContinuousOuterDerivation.restrictCenter_mkQ,
      restrictCenter_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc
        hx hxc hρ hcρ, PoissonBracket.completedCotangent_lie_def]

local notation "Θ" => completedDifferentialToOuterDerivationHom π h hcentral hregular hkernel hopen
  hind c hc hx hxc hρ hcρ

/-- The underlying map of the morphism `θ` is `AlgHom.completedDifferentialToOuterDerivation`. -/
theorem completedDifferentialToOuterDerivationHom_apply (y : ρ.CompletedCotangent hρ) :
    Θ y = θ hx ((ρ.ofCompletedDifferential hρ).symm y) :=
  (rfl)

/-- The value of the morphism `θ` at an element given by a continuous differential. -/
@[simp]
theorem completedDifferentialToOuterDerivationHom_ofCompletedDifferential
    (ξ : CompletedDifferential ι k) : Θ (ρ.ofCompletedDifferential hρ ξ) = θ hx ξ := by
  rw [completedDifferentialToOuterDerivationHom_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The value of the morphism `θ` at `df` is the outer derivation attached to the central element
`c f`. -/
@[simp]
theorem completedDifferentialToOuterDerivationHom_completedD (f : LaurentCoordinateAlgebra ι k) :
    Θ (ρ.completedD hρ f) = centerToOuterDerivation π h hopen.surjective hcentral hregular hkernel
      (continuous_centerDividedDerivation π h hcentral hregular hkernel hopen.isQuotientMap hind)
        (c f) := by
  rw [← PoissonBracket.ofCompletedDifferential_d,
    completedDifferentialToOuterDerivationHom_ofCompletedDifferential,
    completedDifferentialToOuterDerivation_d π h hcentral hregular hkernel hopen hind c hc hx hxc]

/-- The morphism `θ` is continuous. -/
theorem continuous_completedDifferentialToOuterDerivationHom : Continuous Θ :=
  ((continuous_completedDifferentialToOuterDerivation π h hcentral hregular hkernel hopen hind c hc
    hx).comp (ρ.ofCompletedDifferential hρ).symm.continuous).congr fun y ↦
      (completedDifferentialToOuterDerivationHom_apply π h hcentral hregular hkernel hopen hind c hc
        hx hxc hρ hcρ y).symm

/-- **Compatibility with the algebraic differentials.** On finite sums `∑ f dg` the morphism `θ` on
continuous differentials is the morphism `AlgHom.cotangentToOuterDerivation` on the algebraic
differentials of the center, composed with the map of differentials along `c`. -/
theorem completedDifferentialToOuterDerivationHom_toCompleted (α : ρ.Cotangent) :
    Θ (PoissonBracket.Cotangent.toCompleted ρ hρ α) =
      cotangentToOuterDerivation π h hopen.surjective hcentral hregular hkernel
        (continuous_centerDividedDerivation π h hcentral hregular hkernel hopen.isQuotientMap hind)
          (hcρ.cotangentMap α) := by
  induction α using PoissonBracket.Cotangent.inductionOn with
  | d f => simp
  | smul f α ih =>
    simp only [LieRinehartAlgebra.Hom.map_smul_apply, ih, AlgHom.coe_id, id_eq]
  | add α β ihα ihβ => simp only [map_add, ihα, ihβ]

end AlgHom
