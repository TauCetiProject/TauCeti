/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent.Reverse
import TauCeti.Topology.Maps.IsOpenMap.Ray
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The ends of the space of continuation cylinders at the once-broken cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, H)` be a homotopy of
Floer data from `(H₋, J₋)` to `(H₊, J₊)`. A once-broken continuation cylinder from the orbit `x` of
`H₋` to the orbit `z` of `H₊` consists of a continuation cylinder `v` and a connecting trajectory
`g` of one of the two ends, which breaks off at `-∞` or at `+∞`. Suppose that both are regular and
rigid: on `W^{1,q}(ℝ × S¹, V)`, for some `2 < q < ∞`, the linearized operator `D_v` is bijective,
and `D_g` is onto with one-dimensional kernel. This file proves that such a broken cylinder is
exactly one end of the space `TauCeti.SymplecticForm.connectingCylinderSpace` of continuation
cylinders from `x` to `z`: there is an open embedding of a ray `(R₀, ∞)` into this space such that
the sets that contain the end of the ray are those that contain all cylinders close to the broken
one, in the sense of `TauCeti.SymplecticForm.cylinderBreakingFilter`.

* For a trajectory of `(H₋, J₋)` that breaks off at `-∞`, this is
  `TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inl`. The ray
  consists of the cylinders glued from `g` and `v` with neck length `2 R`. They are different for
  different `R`, since `g` crosses a suitable hyperplane transversely, and every cylinder close to
  the broken one is among them.
* For a trajectory of `(H₊, J₊)` that breaks off at `+∞`, this is
  `TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inr`. The point
  reflection `z ↦ -z` turns the homotopy into one from `(-H₊(-t), J₊(-t))` to `(-H₋(-t), J₋(-t))`,
  and exchanges the two kinds of broken cylinders.

The pieces `g` and `v` lie in a compact set `K₀`, and the cylinders from `x` to `z` are considered
in a compact neighbourhood `K` of `K₀`, since the glued cylinders lie near `g` and `v`, not
necessarily in `K₀`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11, on the
  ends of the spaces of solutions of the equation with `s`-dependent data.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {S : ℝ} {K K₀ : Set V}
  {u₀ : ℝ × ℝ → V} {Mm Mp : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]

section NegativeEnd

/-- **A ray of cylinders that contains all cylinders close to a broken one is an end.** Let
`(G_R)_{R > c}` be a continuous injective family of continuation cylinders from `x` to `z` that
converges to `v`, and to `g` after translation by `-2R`. If every cylinder in a neighbourhood of `v`
whose translate by `-2R` lies in a neighbourhood of `g` is `G_{R'}` for some `R'` with
`|R' - R| ≤ 1`, then a ray `(R₀, ∞)` is embedded onto an open set by `R ↦ G_R`, and its end is the
filter of the cylinders close to the broken cylinder `(g, v)`. -/
private theorem exists_isOpenEmbedding_map_atTop_eq_of_glued {x : ω.periodicOrbitsIn Hm K}
    {z : ω.periodicOrbitsIn Hp K} (y : {y : ω.periodicOrbitsIn Hm K // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm K x y.val)
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K y.val z) {c : ℝ} {G₀ : ℝ → C(ℝ × ℝ, V)}
    (hmem : ∀ R > c, ⇑(G₀ R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x z)
    (hG₀ : ContinuousOn G₀ (Ioi c)) (hinj : ∀ R > c, ∀ R' > c, G₀ R = G₀ R' → R = R')
    (hv : Tendsto G₀ atTop (𝓝 v.val))
    (hg : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (G₀ R)) atTop (𝓝 g.val))
    {U W : Set C(ℝ × ℝ, V)} (hU : U ∈ 𝓝 v.val) (hW : W ∈ 𝓝 g.val) {ρ : ℝ}
    (hρ : ∀ w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x z, ∀ R ≥ ρ, w.val ∈ U →
      translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ w.val = G₀ R') :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x z),
      IsOpenEmbedding G ∧ map G atTop = cylinderBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩) := by
  let G : Ioi c → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x z := fun R ↦
    ⟨G₀ R, mem_connectingCylinderSpace.2 (hmem R R.property)⟩
  have hGc : Continuous G := .subtype_mk (continuousOn_iff_continuous_domRestrict.1 hG₀) _
  have hval : Tendsto (Subtype.val : Ioi c → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  have hGv : Tendsto (fun R ↦ (G R).val) atTop (𝓝 v.val) := hv.comp hval
  have hGg : Tendsto (fun R : Ioi c ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (G R).val)
      atTop (𝓝 g.val) := hg.comp hval
  obtain ⟨R₀, hR₀, hemb, hi, hex⟩ := hGc.exists_isOpenEmbedding_comp_inclusion_Ioi
    (fun R R' h ↦ Subtype.ext (hinj R R.property R' R'.property (congrArg Subtype.val h)))
    (P := fun R w ↦ w.val ∈ U ∧ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ W)
    (by
      filter_upwards [hGv.eventually (eventually_mem_nhds_iff.2 hU),
        hGg.eventually (eventually_mem_nhds_iff.2 hW)] with R hRU hRW
      exact Filter.Eventually.and (continuous_subtypeVal.continuousAt.preimage_mem_nhds hRU)
        ((((translationFlow ((1, 0) : ℝ × ℝ)).continuous_toFun _).comp
          continuous_subtypeVal).continuousAt.preimage_mem_nhds hRW))
    (by
      filter_upwards [eventually_ge_atTop ρ, eventually_gt_atTop (c + 1)] with R hRρ hRc w hw
      obtain ⟨R', hR', h⟩ := hρ w R hRρ hw.1 hw.2
      exact ⟨⟨R', show c < R' by linarith [(abs_le.1 hR').1]⟩, hR', Subtype.ext h.symm⟩)
  refine ⟨R₀, _, hemb, le_antisymm (tendsto_cylinderBreakingFilter_inl y g v
    (tendsto_neg_atTop_atBot.comp ((hval.comp hi).const_mul_atTop two_pos)) (hGv.comp hi)
      (hGg.comp hi)) fun T hT ↦ ?_⟩
  -- Conversely, a cylinder close to the broken one is on the ray, far out.
  obtain ⟨R₁, hR₁⟩ := mem_atTop_sets.1 (mem_map.1 hT)
  obtain ⟨ρ', hρ'⟩ := eventually_atTop.1 (hex R₁)
  refine mem_cylinderBreakingFilter_inl_iff.2 ⟨U, hU, W, hW, -(2 * ρ'), fun w hwU σ hσ hwW ↦ ?_⟩
  obtain ⟨R', hR', rfl⟩ := hρ' (-σ / 2) (by linarith) w ⟨hwU, by
    rwa [show -(2 * (-σ / 2)) = σ by ring]⟩
  exact hR₁ R' (Subtype.coe_le_coe.1 hR'.le)

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp S u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))

section Glued

/-- **The parameters of a cylinder glued in two ways are close.** Let
`G_R = (w_R + ξ_R)(· + (R, 0))` be glued from a trajectory `u` with different ends and a cylinder
`v`, with corrections `ξ_R` that tend to zero. If `G_{R n} = G_{R' n}` for parameters `R' n < R n`
that tend to infinity, then `R' n - R n → 0`: the common cylinder, translated by `-2 R n`, is close
to `u` and to a translate of `u` by `2 (R' n - R n)`. -/
private theorem tendsto_two_mul_sub_of_glued_eq {x₀ x : ℝ → V} {u v : C(ℝ × ℝ, V)}
    (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u) (hne : x₀ ≠ x)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0)) {G : ℝ → C(ℝ × ℝ, V)}
    (hG : ∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)))
    (hGu : ∀ z, Tendsto (fun r ↦ G r (z - (2 * r, 0))) atTop (𝓝 (u z))) {R R' : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hR' : Tendsto R' atTop atTop) (hlt : ∀ n, R' n < R n)
    (hGR : ∀ n, G (R n) = G (R' n)) : Tendsto (fun n ↦ 2 * (R' n - R n)) atTop (𝓝 0) := by
  refine hu.tendsto_zero_of_tendsto_comp_add hne fun z ↦ ?_
  have h0 : Tendsto (fun n ↦ continuousValue q (ξ (R' n)) (z - (2 * R n, 0) + (R' n, 0))) atTop
      (𝓝 0) := squeeze_zero_norm
    (fun n ↦ (continuousValue q (ξ (R' n))).norm_coe_le_norm _)
    (by simpa using (((continuousValue (V := V) q).continuous.tendsto 0).comp (hξ.comp hR')).norm)
  have h := ((hGu z).comp hR).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hR'.eventually_ge_atTop (z.1 + 1)] with n hn
  rw [comp_apply, hGR, hG, add_sub_cancel_right,
    preglue_of_le_neg_one (by simp only [Prod.fst_add, Prod.fst_sub]; linarith [hlt n])]
  exact congrArg u (by ext <;> simp; ring)

variable {x₀ x x₁ : ℝ → V} {u v : C(ℝ × ℝ, V)}
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ}
  (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
include hcyl hH hHper hJ hK hJt hx₀ hx₁ hu hlu

/-- **The glued cylinders are different.** Let `G_R = (w_R + ξ_R)(· + (R, 0))` be continuation
cylinders glued from a trajectory `u` with different ends and a cylinder `v`, with corrections `ξ_R`
that tend to zero and satisfy the constraint of a hyperplane transverse to `u`. Then `G_R` and
`G_{R'}` are different for large `R ≠ R'`: a common cylinder, translated by `-2R`, would be close in
`C¹` to `u` and cross the hyperplane twice near `zu`. -/
private theorem exists_forall_eq_of_glued_eq (hne : x₀ ≠ x) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : Tendsto ξ atTop (𝓝 0)) {a : ℝ} {G : ℝ → C(ℝ × ℝ, V)}
    (hG : ∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)))
    (hGmem : ∀ R > a, ⇑(G R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁)
    (hξu : ∀ R > a, pointConstraint q (zu - (R, 0)) lu (ξ R) = 0) :
    ∃ b, ∀ R > b, ∀ R' > b, G R = G R' → R = R' := by
  by_contra! hcon
  -- Otherwise there are such pairs `R' n < R n` with `R' n → ∞`.
  have hpair (n : ℕ) : ∃ R R', max a n < R' ∧ R' < R ∧ G R = G R' := by
    obtain ⟨R, hR, R', hR', h, hne⟩ := hcon (max a n)
    rcases hne.lt_or_gt with hlt | hlt
    exacts [⟨R', R, hR, hlt, h.symm⟩, ⟨R, R', hR', hlt, h⟩]
  choose R R' hR' hlt hGR using hpair
  have haR' (n : ℕ) : a < R' n := (le_max_left _ _).trans_lt (hR' n)
  have htop' : Tendsto R' atTop atTop := tendsto_atTop_mono
    (fun n ↦ (le_max_right _ _).trans (hR' n).le) tendsto_natCast_atTop_atTop
  have htop : Tendsto R atTop atTop := tendsto_atTop_mono (fun n ↦ (hlt n).le) htop'
  have hsub (z : ℝ × ℝ) (r : ℝ) : z - (2 * r, 0) + (r, 0) = z - (r, 0) := by
    ext <;> simp; ring
  have hGu (z : ℝ × ℝ) : Tendsto (fun r ↦ G r (z - (2 * r, 0))) atTop (𝓝 (u z)) :=
    (TendstoLocallyUniformly.tendsto_at (tendstoLocallyUniformly_preglue_add_continuousValue_sub
      (x := x) (u := u) (v := v) hξ) z).congr fun r ↦ by rw [hG, hsub]
  have hshift := tendsto_two_mul_sub_of_glued_eq hu hne hξ hG hGu htop htop' hlt hGR
  -- Both parameters put the common cylinder on the hyperplane at `zu`.
  have hlevel {r : ℝ} (hr : a < r) (hr' : zu.1 + 1 ≤ r) :
      lu (G r (zu - (2 * r, 0))) = lu (u zu) := by
    have h := hξu r hr
    rw [pointConstraint_apply] at h
    rw [hG, hsub, map_add, h, add_zero,
      preglue_of_le_neg_one (by simp only [Prod.fst_sub]; linarith), sub_add_cancel]
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hK hJt hx₀
    hx₁
  have hd := tendstoLocallyUniformly_fderiv_comp_sub_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hK hJt (l := atTop)
    (a := fun n ↦ 2 * R n) (fun n ↦ hE (hGmem _ ((haR' n).trans (hlt n))))
    (htop.const_mul_atTop two_pos) fun z ↦ (hGu z).comp htop
  have h0 := TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq
    (w := fun n z ↦ G (R n) (z - (2 * R n, 0))) (a := fun n ↦ 2 * (R n - R' n)) (e := (1, 0))
    (hd.congr fun n z ↦ (fderiv_comp_sub _).symm)
    ((hu.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt hlu
    (by simpa [← mul_neg] using hshift.neg) (by
      filter_upwards [htop'.eventually_ge_atTop (zu.1 + 1)] with n hn
      have hz : zu + (2 * (R n - R' n)) • ((1, 0) : ℝ × ℝ) - (2 * R n, 0) =
          zu - (2 * R' n, 0) := by
        ext <;> simp; ring
      rw [hz, hlevel ((haR' n).trans (hlt n)) (hn.trans (hlt n).le), hGR, hlevel (haR' n) hn])
  obtain ⟨n, hn⟩ := h0.exists
  linarith [hlt n]

end Glued

variable (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hcyl hH hHper hJ hK hJt hJper hndm hndp

/-- **Continuation cylinders near the broken one are glued ones**, in the form of neighbourhoods.
Let `ξ_R` be the only small corrections of the pre-glued maps that satisfy the constraint and give
continuation cylinders. There are neighbourhoods `U` of `v` and `W` of `u` such that, for large `R`,
every continuation cylinder from `x₀` to `x₁` in `U` whose translate by `-2R` lies in `W` is the
glued one of parameter `R'` for some `R'` with `|R' - R| ≤ 1`. -/
private theorem exists_nhds_forall_exists_eq_glued {x₀ x x₁ : ℝ → V} {u v : C(ℝ × ℝ, V)}
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u)
    (hv : ⇑v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x x₁) (hq : 2 < q) (hqt : q ≠ ∞)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    {r : ℝ} (hr : 0 < r) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q,
      lu (continuousValue q η (zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ → η = ξ R) :
    ∃ U ∈ 𝓝 v, ∃ W ∈ 𝓝 u, ∃ ρ, ∀ w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁, ∀ R ≥ ρ,
      w.val ∈ U → translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∀ z,
          w.val z = preglue x u v R' (z + (R', 0)) + continuousValue q (ξ R') (z + (R', 0)) := by
  -- Pairs of a cylinder and a parameter, filtered by the convergence to the broken cylinder.
  let l : Filter (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁ × ℝ) :=
    comap (fun p ↦ p.1.val) (𝓝 v) ⊓
      comap (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * p.2)) p.1.val) (𝓝 u) ⊓
        comap Prod.snd atTop
  have heval {f : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁ × ℝ → C(ℝ × ℝ, V)}
      {g : C(ℝ × ℝ, V)} (h : Tendsto f l (𝓝 g)) (z : ℝ × ℝ) :
      Tendsto (fun p ↦ f p z) l (𝓝 (g z)) :=
    ((continuous_eval_const (F := C(ℝ × ℝ, V)) z).tendsto _).comp h
  have hwu (z : ℝ × ℝ) : Tendsto (fun p ↦ p.1.val (z - (2 * p.2, 0))) l (𝓝 (u z)) :=
    (heval (tendsto_comap.mono_left (inf_le_left.trans inf_le_right)) z).congr fun p ↦ by
      rw [translationFlow_apply]
      exact congrArg p.1.val (by ext <;> simp [sub_eq_add_neg])
  obtain ⟨s, hs, h⟩ := exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet
    hcyl hH hHper hJ hJper hK hJt hLm hLp hndm hndp hx₀ hx hx₁ hu hv (l := l)
    (w := fun p ↦ p.1.val) (R := Prod.snd) (fun p ↦ mem_connectingCylinderSpace.1 p.1.property)
    (tendsto_comap.mono_left inf_le_right) hwu
    (heval (tendsto_comap.mono_left (inf_le_left.trans inf_le_left))) hq hqt hlu hr hξ
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := Filter.Eventually.exists_mem_nhds_forall_exists_abs_sub_le_one
    (P := fun (p : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁ × ℝ) R' ↦
      ∀ z, p.1.val z = preglue x u v R' (z + (R', 0)) + continuousValue q (ξ R') (z + (R', 0))) h
    (by simpa using hs.neg)
  exact ⟨U, hU, W, hW, ρ, fun w R hR ↦ hρ w R hR⟩

/-- **A cylinder broken at `-∞` is one end of the space of continuation cylinders.** Let `H` be a
smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t` and
cylindrical near the ends, with `J` tamed by `ω` on the compact set `K`. Let the suspended vector
fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in
`K` be nondegenerate. Let `g` be a connecting trajectory of `(H₋, J₋)` from `x` to `y ≠ x` and `v` a
continuation cylinder from `y` to `z`, both with values in a compact set `K₀` of which `K` is a
neighbourhood. Suppose that, for some `2 < q < ∞`, the linearized operator `D_g` on
`W^{1,q}(ℝ × S¹, V)` is onto with one-dimensional kernel and `D_v` is bijective.

Then there is an open embedding of a ray `(R₀, ∞)` into the space of continuation cylinders in `K`
from `x` to `z` such that the sets containing the end of the ray are those containing all cylinders
close to the once-broken cylinder `(g, v)`. -/
theorem exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inl (hq : 2 < q) (hqt : q ≠ ∞)
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀) {x : ω.periodicOrbitsIn Hm K}
    {z : ω.periodicOrbitsIn Hp K} (y : {y : ω.periodicOrbitsIn Hm K // y ≠ x})
    (g : ω.connectingTrajectorySpace Hm Jm K x y.val)
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K y.val z)
    (hgK₀ : ∀ w, g.val w ∈ K₀) (hvK₀ : ∀ w, v.val w ∈ K₀)
    (hsg : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hm w.2) g.val))
    (hkg : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hm w.2) g.val).ker = 1)
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v.val)) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x z),
      IsOpenEmbedding G ∧ map G atTop = cylinderBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderSpaceEquiv v⟩) := by
  have hx := periodicOrbitsIn.hasDerivAt x
  have hy := periodicOrbitsIn.hasDerivAt y.val
  have hz := periodicOrbitsIn.hasDerivAt z
  have hndm' (y : ω.periodicOrbitsIn Hm K) := hndm _ (periodicOrbitsIn.periodic y)
    (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.apply_mem y)
  have hg := isConnectingTrajectory_val g
  have hv := mem_connectingCylinderSpace.1 v.property
  have hne : (x : ℝ → V) ≠ y.val := Subtype.coe_ne_coe.2 y.property.symm
  have hv₀ : ⇑v.val ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K₀ y.val z := by
    obtain ⟨⟨E, hE⟩, hlim⟩ := mem_connectingCylinderSet.1 hv
    obtain ⟨h₁, h₂, -, h₃⟩ := mem_floerCylinderSet.1 hE
    exact mem_connectingCylinderSet.2 ⟨⟨E, mem_floerCylinderSet.2 ⟨h₁, h₂, hvK₀, h₃⟩⟩, hlim⟩
  -- Glue along a hyperplane transverse to `g`.
  obtain ⟨zu, hzu⟩ := hg.exists_fderiv_apply_one_zero_ne_zero (hg.exists_apply_ne_apply_zero hne)
  have hlu : innerSL ℝ (fderiv ℝ g.val zu (1, 0)) (fderiv ℝ g.val zu (1, 0)) ≠ 0 := by
    simpa using hzu
  obtain ⟨r, hr, a, ξ, hξ0, hξ⟩ := exists_tendsto_zero_forall_mem_connectingCylinderSet_iff hcyl hH
    hHper hJ hJper hLm hLp hx (hndm' x) hy (hndm' y.val) hz (hndp _ (periodicOrbitsIn.periodic z) hz
      (periodicOrbitsIn.apply_mem z)) hq hqt hK hJt hK₀ hK₀K { hg with mem := hgK₀ } hv₀ hsg hkg hbv
      hlu
  let G₀ : ℝ → C(ℝ × ℝ, V) := fun R ↦
    ⟨fun w ↦ preglue y.val g.val v.val R (w + (R, 0)) + continuousValue q (ξ R) (w + (R, 0)),
      (((continuous_uncurry_preglue (periodicOrbitsIn.continuous y.val) g.val.continuous
        v.val.continuous).comp (Continuous.prodMk_right R)).add
          (continuousValue q (ξ R)).continuous).comp (continuous_add_const _)⟩
  have hG₀ (R : ℝ) (w : ℝ × ℝ) : G₀ R w =
      preglue y.val g.val v.val R (w + (R, 0)) + continuousValue q (ξ R) (w + (R, 0)) := rfl
  have hmem (R : ℝ) (hR : R > a) :
      ⇑(G₀ R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x z :=
    ((hξ R hR).2.2 _ (hξ R hR).1 (hξ R hR).2.1).2 rfl
  obtain ⟨b, hb⟩ := exists_forall_eq_of_glued_eq hcyl hH hHper hJ hK hJt hx hz hg hlu hne hξ0 hG₀
    hmem fun R hR ↦ (hξ R hR).1
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := exists_nhds_forall_exists_eq_glued hcyl hH hHper hJ hK hJt hJper
    hLm hLp hndm hndp hx hy hz hg hv hq hqt hlu hr ((eventually_gt_atTop a).mono
      fun R hR η h0 hηr ↦ ((hξ R hR).2.2 η ((pointConstraint_apply ..).trans h0) hηr).1)
  have hG₀c : ContinuousOn G₀ (Ioi (max a b)) :=
    (continuousOn_of_forall_mem_connectingCylinderSet_iff hcyl hH hHper hJ hK hJt hy hg hv hq hqt
      hx hz hξ fun R _ ↦ hG₀ R).mono (Ioi_subset_Ioi (le_max_left _ _))
  refine exists_isOpenEmbedding_map_atTop_eq_of_glued (ρ := ρ) y g v
    (fun R hR ↦ hmem R ((le_max_left _ _).trans_lt hR)) hG₀c
    (fun R hR R' hR' ↦ hb R ((le_max_right _ _).trans_lt hR) R' ((le_max_right _ _).trans_lt hR'))
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      (tendstoLocallyUniformly_preglue_add_continuousValue_add hξ0))
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      ((tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := y.val) (u := g.val)
        (v := v.val) hξ0).congr fun R w ↦ ?_)) hU hW fun w R hR hwU hwW ↦ ?_
  · rw [translationFlow_apply, hG₀, show w + (-(2 * R)) • ((1, 0) : ℝ × ℝ) + (R, 0) = w - (R, 0) by
      ext <;> simp; ring]
  · obtain ⟨R', hR', h⟩ := hρ w R hR hwU hwW
    exact ⟨R', hR', ContinuousMap.ext h⟩

end NegativeEnd

/-! ### The positive end, by reflection -/

section Reflection

variable {B : Set V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The reflection `u ↦ (z ↦ u (-z))` of the space of continuous maps on the cylinder. -/
private noncomputable def reflectMaps : C(ℝ × ℝ, V) ≃ₜ C(ℝ × ℝ, V) :=
  (Homeomorph.neg (ℝ × ℝ)).arrowCongr (.refl V)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem reflectMaps_apply (u : C(ℝ × ℝ, V)) (w : ℝ × ℝ) : reflectMaps u w = u (-w) :=
  rfl

/-- The reflection `TauCeti.SymplecticForm.reflectConnectingCylinderSpace` of continuation
cylinders, for the data `(J, 0, H)`, whose reflected perturbation `-0` is `0`. -/
private noncomputable def reflectCylinders (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B} :
    ω.connectingCylinderSpace (fun z ↦ J (-z)) (fun _ _ ↦ 0) (fun z y ↦ -H (-z) y) B
        (periodicOrbitsIn.reverse z) (periodicOrbitsIn.reverse x) ≃ₜ
      ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z :=
  (Homeomorph.setCongr (by simp only [neg_zero, periodicOrbitsIn.coe_reverse])).trans
    (reflectConnectingCylinderSpace (fun _ _ ↦ rfl) hHper)

private theorem reflectCylinders_symm_apply (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) (w : ℝ × ℝ) :
    ((reflectCylinders hHper).symm v).val w = v.val (-w) :=
  coe_reflectConnectingCylinderSpace_symm_apply (fun _ _ ↦ rfl) hHper v w

/-- The linearized operator of the reflection `z ↦ g (-z)` of a map `g` of period one in `t`, for
the reflected data `(J₊(-t), 0, -H₊(-t))`, is onto with kernel of dimension `d` when that of `g` is.
-/
private theorem surjective_and_finrank_ker_floerSobolevOperator_reflect (hHp : Periodic Hp 1)
    (hJp : ∀ t, Jp (t + 1) = Jp t) {g g' : ℝ × ℝ → V} (hg : ∀ s t, g (s, t + 1) = g (s, t))
    (hg' : g' = fun w ↦ g (-w)) {d : ℕ}
    (hsg : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) g))
    (hkg : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hp w.2) g).ker = d) :
    Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jp (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w y ↦ -Hp (-w.2) y) g') ∧
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (Jp (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w y ↦ -Hp (-w.2) y) g').ker = d := by
  -- The operator is that of `g` pulled back by `(s, t) ↦ (-s, 1 - t)`.
  have hop : ω.floerSobolevOperator q
      (fun w y ↦ (Jp (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w y ↦ -Hp (-w.2) y) g' =
      ω.floerSobolevOperator q
        (fun w y ↦ (Jp ((0, 1) - w).2 y).toLinearMap.toContinuousLinearMap)
        (fun _ ↦ -fun _ ↦ 0) (fun w ↦ -Hp ((0, 1) - w).2) fun w ↦ g ((0, 1) - w) := by
    rw [← ω.floerSobolevOperator_comp_neg_eq q
      (J := fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ Hp w.2) (fun _ t ↦ by simp only [hJp t]) (fun _ _ ↦ rfl) (fun _ ↦ hHp) hg,
      hg']
    simp only [Prod.snd_neg, Pi.neg_def, neg_zero]
  rw [hop]
  exact ⟨(ω.surjective_floerSobolevOperator_comp_const_sub_iff q 0 _ _ _ _).2 hsg,
    (ω.finrank_ker_floerSobolevOperator_comp_const_sub q 0 _ _ _ _).trans hkg⟩

/-- The linearized operator of the reflection `z ↦ v (-z)` of a map `v` of period one in `t`, for
the reflected homotopy `(J(-z), 0, -H(-z))`, is bijective when that of `v` is. -/
private theorem bijective_floerSobolevOperator_reflect (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {v v' : ℝ × ℝ → V}
    (hv : ∀ s t, v (s, t + 1) = v (s, t)) (hv' : v' = fun w ↦ v (-w))
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v)) :
    Bijective (ω.floerSobolevOperator q (fun w y ↦ (J (-w) y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z y ↦ -H (-z) y) v') := by
  -- The operator is that of `v` pulled back by `(s, t) ↦ (-s, 1 - t)`.
  have hop : ω.floerSobolevOperator q (fun w y ↦ (J (-w) y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun z y ↦ -H (-z) y) v' =
        ω.floerSobolevOperator q (fun w y ↦ (J ((0, 1) - w) y).toLinearMap.toContinuousLinearMap)
          (fun _ ↦ -fun _ ↦ 0) (fun w ↦ -H ((0, 1) - w)) fun w ↦ v ((0, 1) - w) := by
    rw [← ω.floerSobolevOperator_comp_neg_eq q
      (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0) (Kt := H)
      (fun _ _ ↦ by simp only [hJper]) (fun _ _ ↦ rfl) hHper hv, hv']
    simp only [Pi.neg_def, neg_zero]
  rw [hop]
  exact (ω.bijective_floerSobolevOperator_comp_const_sub_iff q 0 _ _ _ _).2 hbv

/-- **The reflection exchanges the two kinds of breaking.** It takes the filter of the cylinders
that break at `-∞` into the reflections of `g` and `v` to that of the cylinders that break at `+∞`
into `v` and `g`. -/
private theorem map_reflectCylinders_cylinderBreakingFilter
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z})
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp B y.val z)
    (hy : periodicOrbitsIn.reverse y.val ≠ periodicOrbitsIn.reverse z)
    (g' : ω.connectingTrajectorySpace (fun t y ↦ -Hp (-t) y) (fun t ↦ Jp (-t)) B
      (periodicOrbitsIn.reverse z) (periodicOrbitsIn.reverse y.val))
    (hg' : ∀ w, g'.val w = g.val (-w)) :
    map (reflectCylinders hHper) (cylinderBreakingFilter (x := periodicOrbitsIn.reverse z)
        (z := periodicOrbitsIn.reverse x) (Jp := fun t ↦ Jm (-t))
          (.inl ⟨⟨periodicOrbitsIn.reverse y.val, hy⟩,
          Quotient.mk _ g', connectingCylinderSpaceEquiv ((reflectCylinders hHper).symm v)⟩)) =
      cylinderBreakingFilter (Jm := Jm)
        (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩) := by
  have hNg : g'.val = reflectMaps g.val :=
    ContinuousMap.ext fun w ↦ (hg' w).trans (reflectMaps_apply _ w).symm
  have hflow (t : ℝ) (u : C(ℝ × ℝ, V)) : reflectMaps (translationFlow ((1, 0) : ℝ × ℝ) t u) =
      translationFlow ((1, 0) : ℝ × ℝ) (Equiv.neg ℝ t) (reflectMaps u) := by
    ext w
    simp only [reflectMaps_apply, translationFlow_apply, Equiv.neg_apply]
    exact congrArg u (by ext <;> simp [add_comm])
  have hNv {z' : ω.periodicOrbitsIn Hp B}
      (u : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z') :
      ((reflectCylinders hHper).symm u).val = reflectMaps u.val :=
    ContinuousMap.ext fun w ↦ by rw [reflectCylinders_symm_apply, reflectMaps_apply]
  have hval : Subtype.val ∘ (reflectCylinders (ω := ω) (J := J) (x := x) (z := z) hHper).symm =
      reflectMaps ∘ Subtype.val := funext hNv
  rw [cylinderBreakingFilter_inl, cylinderBreakingFilter_inr, hNg, hNv v,
    ← Homeomorph.coe_toEquiv, ← Filter.comap_equiv_symm, comap_comap]
  refine (congrArg (fun f ↦ comap f _) hval).trans ?_
  rw [← comap_comap, comap_inf, reflectMaps.comap_nhds_eq, reflectMaps.symm_apply_apply,
    Flow.comap_passingFilter reflectMaps (Equiv.neg ℝ) hflow]
  congr 3
  exact comap_neg_atBot

end Reflection

section PositiveEnd

/-- **A cylinder broken at `+∞` is one end of the space of continuation cylinders.** Under the
assumptions of `TauCeti.SymplecticForm.`
`exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inl` on the data and on `K₀` and `K`,
let `v` be a continuation cylinder from `x` to `y` and `g` a connecting trajectory of `(H₊, J₊)`
from `y` to `z ≠ y`, both with values in `K₀`. Suppose that, for some `2 < q < ∞`, the linearized
operator `D_g` on `W^{1,q}(ℝ × S¹, V)` is onto with one-dimensional kernel and `D_v` is bijective.

Then there is an open embedding of a ray `(R₀, ∞)` into the space of continuation cylinders in `K`
from `x` to `z` such that the sets containing the end of the ray are those containing all cylinders
close to the once-broken cylinder `(v, g)`. -/
theorem exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inr
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp S u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    {x : ω.periodicOrbitsIn Hm K} {z : ω.periodicOrbitsIn Hp K}
    (y : {y : ω.periodicOrbitsIn Hp K // y ≠ z})
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x y.val)
    (g : ω.connectingTrajectorySpace Hp Jp K y.val z)
    (hvK₀ : ∀ w, v.val w ∈ K₀) (hgK₀ : ∀ w, g.val w ∈ K₀)
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v.val))
    (hsg : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hp w.2) g.val))
    (hkg : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hp w.2) g.val).ker = 1) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x z),
      IsOpenEmbedding G ∧ map G atTop = cylinderBreakingFilter (Jm := Jm)
        (.inr ⟨y, connectingCylinderSpaceEquiv v, Quotient.mk _ g⟩) := by
  have hHm := hcyl.periodic_hamiltonian_neg hHper
  have hHp := hcyl.periodic_hamiltonian_pos hHper
  have hJpper := hcyl.periodic_almostComplex_pos hJper
  have hg := isConnectingTrajectory_val g
  obtain ⟨⟨E, hvE⟩, -⟩ := mem_connectingCylinderSet.1 (mem_connectingCylinderSpace.1 v.property)
  have hne : periodicOrbitsIn.reverse y.val ≠ periodicOrbitsIn.reverse z :=
    periodicOrbitsIn.reverse_injective.ne y.property
  let g' : ω.connectingTrajectorySpace (fun t y ↦ -Hp (-t) y) (fun t ↦ Jp (-t)) K
      (periodicOrbitsIn.reverse z) (periodicOrbitsIn.reverse y.val) :=
    ⟨g.val.comp ⟨Neg.neg, continuous_neg⟩, mem_connectingTrajectorySpace.2 (hg.comp_neg hHp)⟩
  have hg' : ⇑g'.val = fun w ↦ g.val (-w) := ContinuousMap.coe_comp _ _
  have hv' : ⇑((reflectCylinders hHper).symm v).val = fun w ↦ v.val (-w) :=
    funext (reflectCylinders_symm_apply hHper v)
  obtain ⟨hsg', hkg'⟩ := surjective_and_finrank_ker_floerSobolevOperator_reflect (q := q) hHp
    hJpper hg.periodic hg' hsg hkg
  obtain ⟨R₀, G, hG, hGb⟩ := exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inl
    (J := fun z ↦ J (-z)) (H := fun z y ↦ -H (-z) y) (Jp := fun t ↦ Jm (-t))
    (by simpa only [neg_zero] using hcyl.comp_neg) hH.uncurry_neg_comp_neg
    (fun s t ↦ Periodic.comp_neg (f := fun t y ↦ -H (-s, t) y) (fun t ↦ by simp only [hHper]) t)
    (hJ.comp (g := fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (contDiff_fst.neg.prodMk contDiff_snd)) hK (fun z ↦ hJt (-z))
    (fun s t ↦ Periodic.comp_neg (f := fun t ↦ J (-s, t)) (hJper (-s)) t)
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLp)
    (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hLm)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLp _
      ((hcyl.contDiff_endData_pos hJ hH).2.of_le (by simp)) hHp hndp)
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hLm _
      ((hcyl.contDiff_endData_neg hJ hH).2.of_le (by simp)) hHm hndm)
    hq hqt hK₀ hK₀K (x := periodicOrbitsIn.reverse z) (z := periodicOrbitsIn.reverse x)
    ⟨periodicOrbitsIn.reverse y.val, hne⟩ g' ((reflectCylinders hHper).symm v)
    (fun w ↦ by rw [hg']; exact hgK₀ (-w))
    (fun w ↦ by rw [reflectCylinders_symm_apply]; exact hvK₀ (-w))
    hsg' hkg' (bijective_floerSobolevOperator_reflect hHper hJper
      (periodic_of_mem_floerCylinderSet hvE) hv' hbv)
  refine ⟨R₀, reflectCylinders hHper ∘ G, (reflectCylinders hHper).isOpenEmbedding.comp hG, ?_⟩
  rw [← Filter.map_map, hGb]
  exact map_reflectCylinders_cylinderBreakingFilter hHper y v g hne g' (congrFun hg')

end PositiveEnd

end TauCeti.SymplecticForm
