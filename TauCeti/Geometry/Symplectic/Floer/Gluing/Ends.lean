/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Breaking
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Gluing.End
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite

/-!
# The ends of a one-dimensional moduli space of connecting trajectories

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `x₀` and `x₁` be one-periodic
orbits between which trajectories of the Floer equation can break at most once, for instance
because their Conley–Zehnder indices differ by two. Suppose that there are finitely many
once-broken trajectories from `x₀` to `x₁`, and that they are regular and rigid. Each of them is one
end of the moduli space of connecting trajectories modulo translation
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace`).
This file proves that the moduli space has no other ends
(`TauCeti.SymplecticForm.exists_isCompact_compl_iUnion_range_connectingModuliSpace`): there are
open embeddings of a ray `(R₀, ∞)` into the moduli space, one for each once-broken trajectory, such
that

* the images of different rays are disjoint;
* along each ray, the trajectories converge to the corresponding broken trajectory;
* the complement of all the rays is compact.

When the Conley–Zehnder indices of `x₀` and `x₁` differ by two and the linearized operators on
`W^{1,2}` of all nonstationary trajectories are onto, there are finitely many once-broken
trajectories (`TauCeti.SymplecticForm.finite_brokenModuliSpace_of_orbitConleyZehnderIndex_eq`). The
gluing theorem needs the linearized operators of their members to be onto with one-dimensional
kernels on `W^{1,q}` for some `2 < q < ∞`. This follows from surjectivity on `W^{1,2}`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.surjective_floerSobolevOperator_iff` and
`TauCeti.SymplecticForm.IsConnectingTrajectory.finrank_ker_floerSobolevOperator_eq_one`), so the
theorem applies without a further condition on the operators
(`TauCeti.SymplecticForm.exists_isCompact_compl_iUnion_range_of_orbitConleyZehnderIndex_eq`).
Modulo two, the number of once-broken trajectories is the matrix entry at `(x₀, x₁)` of the square
of the Floer differential, which counts trajectories modulo translation between orbits of index
difference one. That this number is even is not proved here: it uses in addition that the moduli
space is a one-manifold.

As in the gluing theorem, the glued trajectories lie near the broken ones, but not necessarily in
the same compact set. So the broken trajectories are assumed to lie in a compact set `K₀` of which
the confining set `K` is a neighbourhood.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the ends of the one-dimensional moduli spaces and `∂² = 0`.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of trajectories, their compactification and the gluing theorem.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Families converging to different broken trajectories are disjoint.** If two families of
connecting trajectories from `x₀` to `x₁`, parametrized by rays, converge to different once-broken
trajectories, then far out on the two rays their classes are different. -/
private theorem exists_forall_mk_ne_mk_of_tendsto
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {b b' : ω.BrokenModuliSpace H J K x₀ x₁} (hbb' : b ≠ b')
    {u : ω.connectingTrajectorySpace H J K x₀ b.1} {v : ω.connectingTrajectorySpace H J K b.1 x₁}
    {u' : ω.connectingTrajectorySpace H J K x₀ b'.1}
    {v' : ω.connectingTrajectorySpace H J K b'.1 x₁}
    (hu : Quotient.mk _ u = b.2.1) (hv : Quotient.mk _ v = b.2.2)
    (hu' : Quotient.mk _ u' = b'.2.1) (hv' : Quotient.mk _ v' = b'.2.2) {r r' : ℝ}
    {G : Ioi r → ω.connectingTrajectorySpace H J K x₀ x₁}
    {G' : Ioi r' → ω.connectingTrajectorySpace H J K x₀ x₁}
    (hGu : Tendsto (fun R : Ioi r ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G R).val) atTop
      (𝓝 u.val))
    (hGv : Tendsto (fun R : Ioi r ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G R).val) atTop
      (𝓝 v.val))
    (hGu' : Tendsto (fun R : Ioi r' ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G' R).val) atTop
      (𝓝 u'.val))
    (hGv' : Tendsto (fun R : Ioi r' ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G' R).val) atTop
      (𝓝 v'.val)) :
    ∃ M : ℝ, ∀ R : Ioi r, M < R → ∀ R' : Ioi r', M < R' →
      (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁) ≠ Quotient.mk _ (G' R') := by
  by_contra! hcon
  choose R hR R' hR' heq using fun n : ℕ ↦ hcon n
  have hRt : Tendsto R atTop atTop :=
    tendsto_Ioi_atTop.2 (tendsto_atTop_mono (fun n ↦ (hR n).le) tendsto_natCast_atTop_atTop)
  have hRt' : Tendsto R' atTop atTop :=
    tendsto_Ioi_atTop.2 (tendsto_atTop_mono (fun n ↦ (hR' n).le) tendsto_natCast_atTop_atTop)
  -- The trajectory `G' (R' n)` is the translate of `G (R n)` by `c n`.
  choose c hc using fun n ↦ ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1 (heq n).symm
  have hcn (n : ℕ) (a : ℝ) : translationFlow ((1, 0) : ℝ × ℝ) a (G' (R' n)).val =
      translationFlow ((1, 0) : ℝ × ℝ) (a + c n) (G (R n)).val := by
    rw [Flow.map_add, hc]
  -- So the trajectories `G (R n)` converge to both broken trajectories.
  have hu₂ := (hGu'.comp hRt').congr fun n ↦ hcn n _
  have hv₂ := (hGv'.comp hRt').congr fun n ↦ hcn n _
  obtain ⟨⟨x, hx, h₀, h₁⟩, p₀, p₁⟩ := b
  obtain ⟨⟨y, hy, h₀', h₁'⟩, p₀', p₁'⟩ := b'
  obtain ⟨rfl, ⟨e, he⟩, e', he'⟩ := exists_translationFlow_eq_and_of_tendsto hH hHper hJ hJper hK
    hJt hx₀ hx hx₁ h₀ h₁ hy h₀' h₁' (isConnectingTrajectory_val u) (isConnectingTrajectory_val v)
    (isConnectingTrajectory_val u') (isConnectingTrajectory_val v') (hGu.comp hRt) (hGv.comp hRt)
    hu₂ hv₂
  have h₂ : p₀' = p₀ :=
    hu'.symm.trans <| (ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨e, he⟩).trans hu
  have h₃ : p₁' = p₁ :=
    hv'.symm.trans <| (ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨e', he'⟩).trans hv
  exact hbb' (by rw [h₂, h₃])

/-- **The ends of the moduli space are the broken trajectories.** Let `H` and `J` be smooth of
period one in `t`, with a globally Lipschitz suspended Hamiltonian vector field, and let `K` be a
compact set on which `ω` tames `J` and in which all one-periodic orbits are nondegenerate. Let
`x₀ ≠ x₁` be orbits between which trajectories break at most once: some function `μ` of loops
increases by at least one along every nonstationary connecting trajectory in `K` between orbits, and
`μ x₁ < μ x₀ + 3`. Suppose that there are finitely many once-broken trajectories in `K` from `x₀` to
`x₁`, that they lie in a compact set `K₀` of which `K` is a neighbourhood, and that, for some
`2 < q < ∞`, the linearized operators on `W^{1,q}(ℝ × S¹, V)` of both of their members are onto with
kernels of dimension one. Then there are families `G b R`, `R > R₀`, of connecting trajectories in
`K` from `x₀` to `x₁`, one for each once-broken trajectory `b`, such that

* the classes of the `G b R` define open embeddings of `(R₀, ∞)` into the moduli space
  `TauCeti.SymplecticForm.ConnectingModuliSpace`, with disjoint images for different `b`;
* the complement of the union of these images is compact;
* the translates of `G b R` by `-R` and by `R` converge, as `R → ∞`, to trajectories `u` and `v`
  whose classes are the two members of `b`, and the classes of the `G b R` leave every compact set
  of the moduli space. -/
theorem exists_isCompact_compl_iUnion_range_connectingModuliSpace (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 3) [Finite (ω.BrokenModuliSpace H J K x₀ x₁)]
    {K₀ : Set V} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hreg : ∀ x : ℝ → V, (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) →
      x₀ ≠ x → x ≠ x₁ → ∀ u v, ω.IsConnectingTrajectory H J K x₀ x u →
      ω.IsConnectingTrajectory H J K x x₁ v → ∀ w ∈ ({u, v} : Set (ℝ × ℝ → V)),
        (∀ z, w z ∈ K₀) ∧
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w) ∧
        Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) w).ker = 1) :
    ∃ (R₀ : ℝ) (G : ω.BrokenModuliSpace H J K x₀ x₁ → Ioi R₀ →
        ω.connectingTrajectorySpace H J K x₀ x₁),
      (∀ b, Continuous (G b)) ∧
      (∀ b, IsOpenEmbedding fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      Pairwise (Disjoint on fun b ↦ range fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      IsCompact (⋃ b, range fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁))ᶜ ∧
      ∀ b, (∃ u v, Quotient.mk _ u = b.2.1 ∧ Quotient.mk _ v = b.2.2 ∧
          Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G b R).val) atTop
            (𝓝 u.val) ∧
          Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G b R).val) atTop
            (𝓝 v.val)) ∧
        Tendsto (fun R ↦ (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
          (cocompact _) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by simp)
  have hJ2 := hJ.of_le (m := 2) (by simp)
  choose u hu using fun b : ω.BrokenModuliSpace H J K x₀ x₁ ↦ Quotient.exists_rep b.2.1
  choose v hv using fun b : ω.BrokenModuliSpace H J K x₀ x₁ ↦ Quotient.exists_rep b.2.2
  -- The gluing theorem gives one end for every broken trajectory.
  have hend (b : ω.BrokenModuliSpace H J K x₀ x₁) := by
    have hub := isConnectingTrajectory_val (u b)
    have hvb := isConnectingTrajectory_val (v b)
    obtain ⟨hx, h₀, h₁⟩ := b.1.property
    have hr := hreg _ hx h₀ h₁ _ _ hub hvb
    obtain ⟨huK, hsu, hku⟩ := hr _ (mem_insert _ _)
    obtain ⟨hvK, hsv, hkv⟩ := hr _ (mem_insert_of_mem _ rfl)
    exact exists_isOpenEmbedding_connectingModuliSpace hq hqt hH hHper hJ hJper hK hJt hL hnd hK₀
      hK₀K hx₀ hx hx₁ { hub with mem := huK } { hvb with mem := hvK }
      (hub.exists_apply_ne_apply_zero h₀) (hvb.exists_apply_ne_apply_zero h₁) hsu hku hsv hkv
  choose r G hGc hGo hGu hGv hGco hGn using hend
  -- Far out, the ends are disjoint.
  have hdisj (b b' : ω.BrokenModuliSpace H J K x₀ x₁) : ∃ M : ℝ, b ≠ b' →
      ∀ R : Ioi (r b), M < R → ∀ R' : Ioi (r b'), M < R' →
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁) ≠
          Quotient.mk _ (G b' R') := by
    rcases eq_or_ne b b' with rfl | h
    · exact ⟨0, fun h ↦ (h rfl).elim⟩
    · obtain ⟨M, hM⟩ := exists_forall_mk_ne_mk_of_tendsto hH2 hHper hJ2 hJper hK hJt hx₀ hx₁ h
        (hu b) (hv b) (hu b') (hv b') (hGu b) (hGv b) (hGu b') (hGv b')
      exact ⟨M, fun _ ↦ hM⟩
  choose M hM using hdisj
  obtain ⟨M₁, hM₁⟩ := Finite.exists_le r
  obtain ⟨M₂, hM₂⟩ := Finite.exists_le fun p : _ × _ ↦ M p.1 p.2
  let R₀ := max M₁ M₂
  have hrR (b) : r b ≤ R₀ := (hM₁ b).trans (le_max_left _ _)
  let i (b) : Ioi R₀ → Ioi (r b) := inclusion (Ioi_subset_Ioi (hrR b))
  have hi (b) : IsOpenEmbedding (i b) := .inclusion _ (isOpen_Ioi.preimage continuous_subtypeVal)
  have hit (b) : Tendsto (i b) atTop atTop :=
    tendsto_Ioi_atTop.2 (tendsto_comp_val_Ioi_atTop.2 tendsto_id)
  have ho (b) := (hGo b).comp (hi b)
  refine ⟨R₀, fun b ↦ G b ∘ i b, fun b ↦ (hGc b).comp (hi b).continuous, ho, fun b b' hbb' ↦ ?_, ?_,
    fun b ↦ ⟨⟨u b, v b, hu b, hv b, (hGu b).comp (hit b), (hGv b).comp (hit b)⟩,
      (hGco b).comp (hit b)⟩⟩
  · rw [onFun, disjoint_range_iff]
    have hMb : M b b' ≤ R₀ := (hM₂ (b, b')).trans (le_max_right _ _)
    exact fun R R' ↦
      hM b b' hbb' (i b R) (hMb.trans_lt R.property) (i b' R') (hMb.trans_lt R'.property)
  · -- Trajectories close to a broken one lie in its end, so compactness applies to the complement.
    refine isCompact_of_isClosed_of_forall_brokenModuliSpace hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁
      hne μ hμ hμx (isOpen_iUnion fun b ↦ (ho b).isOpen_range).isClosed_compl fun b ↦ ?_
    obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hGn b R₀
    refine ⟨u b, v b, hu b, hv b, U, hU, W, hW, ρ, fun w R hR hwU hwW ↦ notMem_compl_iff.2 ?_⟩
    obtain ⟨R', hR', h⟩ := hρ w R hR hwU hwW
    exact mem_iUnion.2 ⟨b, ⟨R', hR'⟩, h⟩

end Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0} {x₀ x₁ : ℝ → F}

/-- **The ends of the moduli space for index difference two.** Let `H` and `J` be smooth and
one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫` and the suspended Hamiltonian vector
field of `H` globally Lipschitz, and let `K` be a compact set in which all one-periodic orbits are
nondegenerate. Suppose that the linearized operator on `W^{1,2}` of every nonstationary connecting
trajectory in `K` is surjective, and that the Conley–Zehnder index of the orbit `x₁` is that of `x₀`
plus two. Suppose also that the once-broken trajectories in `K` from `x₀` to `x₁` lie in a compact
set `K₀` of which `K` is a neighbourhood.

Then there are finitely many once-broken trajectories `b` in `K` from `x₀` to `x₁`, and families
`G b R`, `R > R₀`, of connecting trajectories in `K` from `x₀` to `x₁` whose classes define open
embeddings of `(R₀, ∞)` into the moduli space, with disjoint images whose union has compact
complement. As `R → ∞`, the `G b R` converge to the broken trajectory `b`, and their classes leave
every compact set of the moduli space. -/
theorem exists_isCompact_compl_iUnion_range_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 2)
    {K₀ : Set F} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hmem : ∀ x : ℝ → F, (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) →
      x₀ ≠ x → x ≠ x₁ → ∀ u v, ω.IsConnectingTrajectory H J K x₀ x u →
      ω.IsConnectingTrajectory H J K x x₁ v → ∀ z, u z ∈ K₀ ∧ v z ∈ K₀) :
    Finite (ω.BrokenModuliSpace H J K x₀ x₁) ∧
    ∃ (R₀ : ℝ) (G : ω.BrokenModuliSpace H J K x₀ x₁ → Ioi R₀ →
        ω.connectingTrajectorySpace H J K x₀ x₁),
      (∀ b, Continuous (G b)) ∧
      (∀ b, IsOpenEmbedding fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      Pairwise (Disjoint on fun b ↦ range fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      IsCompact (⋃ b, range fun R ↦
        (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁))ᶜ ∧
      ∀ b, (∃ u v, Quotient.mk _ u = b.2.1 ∧ Quotient.mk _ v = b.2.2 ∧
          Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G b R).val) atTop
            (𝓝 u.val) ∧
          Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G b R).val) atTop
            (𝓝 v.val)) ∧
        Tendsto (fun R ↦ (Quotient.mk _ (G b R) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
          (cocompact _) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH₃ : ContDiff ℝ 3 (uncurry H) := hH.of_le (by simp)
  have hJ₂ := hJ.of_le (m := 2) (by simp)
  have hcl := hK.isClosed
  have hcont {y : ℝ → F} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) :
      Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  have hfin := finite_brokenModuliSpace_of_orbitConleyZehnderIndex_eq hω hH hHper hJ hJper hK hJc hL
    hnd hreg hx₀ hx₁ hindex
  obtain ⟨μ, hμcz, hμ⟩ := exists_eq_orbitConleyZehnderIndex_and_add_one_le hω hH₃ hHper hJ₂ hJper
    hK.isClosed hJc hL hnd hreg
  have hμx : μ x₁ = μ x₀ + 2 := by
    rw [hμcz _ (hcont hx₁), hμcz _ (hcont hx₀), hindex]
  have hne : x₀ ≠ x₁ := by
    rintro rfl
    linarith
  -- The gluing theorem is applied with the exponent `3`.
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h₂₃ : (2 : ℝ≥0∞) < 3 := by norm_num
  -- A trajectory along which the index increases by one is regular and rigid on `W^{1,3}`.
  have hrigid {y₀ y₁ : ℝ → F} (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
      (hy₁ : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) (hy : y₀ ≠ y₁)
      {w : ℝ × ℝ → F} (hw : ω.IsConnectingTrajectory H J K y₀ y₁ w) (h : μ y₁ = μ y₀ + 1) :
      Surjective (ω.floerSobolevOperator 3
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w) ∧
      Module.finrank ℝ (ω.floerSobolevOperator 3
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          w).ker = 1 := by
    have hs := hreg _ _ w hw (hw.exists_apply_ne_apply_zero hy)
    have hnd₀ := hnd _ hw.left_periodic hy₀ (hw.left_mem hcl)
    have hnd₁ := hnd _ hw.right_periodic hy₁ (hw.right_mem hcl)
    rw [hμcz _ (hcont hy₀), hμcz _ (hcont hy₁)] at h
    exact ⟨(hw.surjective_floerSobolevOperator_iff hω hH₃ hHper hJ₂ hJper hJc hL hy₀ hnd₀ hy₁ hnd₁
        le_rfl ENNReal.ofNat_ne_top h₂₃.le ENNReal.ofNat_ne_top).1 hs,
      hw.finrank_ker_floerSobolevOperator_eq_one hω hH₃ hHper hJ₂ hJper hJc hL hy₀ hnd₀ hy₁ hnd₁ h
        hs h₂₃.le ENNReal.ofNat_ne_top⟩
  refine ⟨hfin, exists_isCompact_compl_iUnion_range_connectingModuliSpace h₂₃ ENNReal.ofNat_ne_top
    hH hHper hJ hJper hK (fun t x _ ↦ (hJc t x).tames) hL hnd hx₀ hx₁ hne μ hμ (by linarith) hK₀
    hK₀K fun x hx h₀ h₁ u v hu hv ↦ ?_⟩
  -- The index increases by one along each of the two members of a broken trajectory.
  have hμ₀ := hμ _ _ hx₀ hx _ hu (hu.exists_apply_ne_apply_zero h₀)
  have hμ₁ := hμ _ _ hx hx₁ _ hv (hv.exists_apply_ne_apply_zero h₁)
  rintro w (rfl | rfl)
  · exact ⟨fun z ↦ (hmem x hx h₀ h₁ _ _ hu hv z).1, hrigid hx₀ hx h₀ hu (by linarith)⟩
  · exact ⟨fun z ↦ (hmem x hx h₀ h₁ _ _ hu hv z).2, hrigid hx hx₁ h₁ hv (by linarith)⟩

end TauCeti.SymplecticForm
