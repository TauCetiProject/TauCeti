/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import TauCeti.Geometry.Contact.ClosedOrbit.Basic
public import TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Morse–Bott periodic data of a stable Hamiltonian structure

Let `(α, ω)` be a stable Hamiltonian structure on a boundaryless manifold `M`, with characteristic
vector field `R`, hyperplane field `ξ = ker α` and complete characteristic flow `φ`. The
compactness theorem of Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder for holomorphic curves in
`ℝ × M` assumes the closed orbits of `R` to be nondegenerate or, more generally, **Morse–Bott**:
for every `T > 0` the set `N_T` of `T`-periodic points, the fixed points of `φ_T`, is a closed
submanifold, its tangent space at each point `p` is the eigenspace of the monodromy `dφ_T(p)` for
the eigenvalue `1`, and the restriction of `ω` to `N_T` has locally constant rank. The closed-`α`
(Levi-flat) ends of cylindrical Heegaard Floer homology are of this kind: there every point is
periodic, so the closed orbits come in families and none of them is nondegenerate.

**The monodromy at a periodic point.** At a point `p` with `φ_T(p) = p`, the monodromy fixes
`R(p)` and preserves `ξ_p`, where it restricts to the linearized return map `A`. So its eigenspace
for `1` is the eigenspace of `A` for `1` plus the line of `R(p)`
(`TauCeti.SmoothForm.IsStableHamiltonian.eigenspace_mfderiv_flowOf_one`), of one more dimension
(`TauCeti.SmoothForm.IsStableHamiltonian.finrank_eigenspace_mfderiv_flowOf_one`). Hence it is the
line of `R(p)` exactly when `1` is not an eigenvalue of `A`
(`TauCeti.SmoothForm.IsStableHamiltonian.eigenspace_mfderiv_flowOf_one_eq_span_iff`): a closed
orbit is nondegenerate exactly when the eigenspace of its monodromy for `1` is the line of `R`
(`TauCeti.SmoothForm.IsStableHamiltonian.isNondegenerateOrbit_mk_iff_eigenspace_eq_span`).

**Morse–Bott submanifolds of periodic points.** As for Morse–Bott functions
(`TauCeti.IsMorseBottFamily`), the components of `N_T`, which may have different dimensions, are
presented by smooth embeddings `i : S → M`. Such an embedding is a **Morse–Bott submanifold of
`T`-periodic points** (`TauCeti.SmoothForm.IsStableHamiltonian.IsMorseBottPeriodSubmanifold`) when
its points are fixed by `φ_T`, the image of its differential at each point is the eigenspace of
the monodromy for `1`, and the rank of the pulled-back form `i^* ω` is locally constant. A family
of such embeddings **exhibits `N_T` as a Morse–Bott submanifold**
(`TauCeti.SmoothForm.IsStableHamiltonian.IsMorseBottPeriodFamily`) when the images of its nonempty
boundaryless pieces are exactly the connected components of `N_T`, each for one index. Then:

* the pieces cover `N_T` (`IsMorseBottPeriodFamily.iUnion_range`), and each is closed
  (`IsMorseBottPeriodFamily.isClosed_range`) and invariant under the flow
  (`IsMorseBottPeriodFamily.characteristicFlow_mem_range`): the orbit of a `T`-periodic point
  consists of `T`-periodic points and is connected;
* `R` is tangent to every piece
  (`IsMorseBottPeriodSubmanifold.characteristicVectorField_mem_range_mfderiv`), and the dimension of
  a piece is one more than that of the eigenspace of the linearized return map for `1` at any of its
  points (`IsMorseBottPeriodSubmanifold.finrank_eq_finrank_eigenspace_add_one`); so a piece is never
  a point, and the closed orbits of period `T` through a piece are nondegenerate exactly when the
  piece is one-dimensional
  (`IsMorseBottPeriodSubmanifold.isNondegenerateOrbit_mk_iff_finrank_eq_one`).

On the circle `AddCircle p` with the contact form `dt`, whose flow is the translation flow, every
point is `T`-periodic for `T ∈ p ℤ`, and the whole circle is the only piece
(`AddCircle.isMorseBottPeriodFamily_timeForm`).

## Main definitions

* `TauCeti.SmoothForm.IsStableHamiltonian.IsMorseBottPeriodSubmanifold`: a smooth embedding whose
  image consists of `T`-periodic points, with tangent spaces the eigenspaces of the monodromy for
  `1` and pulled-back `ω` of locally constant rank.
* `TauCeti.SmoothForm.IsStableHamiltonian.IsMorseBottPeriodFamily`: a family of such embeddings
  whose images are the connected components of the set of `T`-periodic points.

## Main results

* `TauCeti.SmoothForm.IsStableHamiltonian.eigenspace_mfderiv_flowOf_one`,
  `TauCeti.SmoothForm.IsStableHamiltonian.finrank_eigenspace_mfderiv_flowOf_one`: the eigenspace of
  the monodromy for `1` is that of the linearized return map plus the line of `R`.
* `TauCeti.SmoothForm.IsStableHamiltonian.isNondegenerateOrbit_mk_iff_eigenspace_eq_span`: a closed
  orbit is nondegenerate exactly when that eigenspace is the line of `R`.
* `IsMorseBottPeriodSubmanifold.isNondegenerateOrbit_mk_iff_finrank_eq_one`, in the namespace
  `TauCeti.SmoothForm.IsStableHamiltonian`: the closed orbits of period `T` through a Morse–Bott
  piece are nondegenerate exactly when it is a curve.
* `TauCeti.SmoothForm.IsStableHamiltonian.IsMorseBottPeriodFamily.characteristicFlow_mem_range`:
  the pieces are invariant under the characteristic flow.
* `AddCircle.isMorseBottPeriodFamily_timeForm`: the circle with `dt`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 799–888,
  arXiv:math/0308183, §§2.1 and 2.3 (Morse–Bott contact forms and stable Hamiltonian structures).
* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford University,
  2002, §1.1 (the Morse–Bott condition on the spaces of periodic Reeb orbits).
-/

public section

noncomputable section

open Function Manifold Module Set
open scoped Manifold Topology

namespace TauCeti.SmoothForm.IsStableHamiltonian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  (h : α.IsStableHamiltonian ω) (hc : IsCompleteVectorField (α.characteristicVectorField ω))

/-! ### The eigenspace of the monodromy for `1` -/

section Monodromy

variable {T : ℝ} {p : M} (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
  (hp : flowOf (α.characteristicVectorField ω) T p = p)
include h hT hp

/-- At a point returning to itself at time `T`, the monodromy `dφ_T(p)` fixes `R(p)`. -/
private theorem mfderiv_flowOf_characteristicVectorField_self :
    mfderiv I I (flowOf (α.characteristicVectorField ω) T) p (α.characteristicVectorField ω p) =
      α.characteristicVectorField ω p :=
  -- The tangent spaces at `flowOf _ T p` and at `p` are both the model space `E`, so
  -- `congrArg _ hp` is a well-typed equation of vectors in `E`.
  (mfderiv_flowOf_apply_self (h.contMDiff_characteristicVectorField.of_le (by simp)) hT).trans
    (congrArg (α.characteristicVectorField ω) hp)

/-- **The eigenspace of the monodromy for `1`.** At a point `p` returning to itself at time `T`,
the vectors fixed by the monodromy `dφ_T(p)` are the vectors of `ξ_p` fixed by the linearized
return map, plus the multiples of `R(p)`. -/
theorem eigenspace_mfderiv_flowOf_one :
    End.eigenspace (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap 1 =
      (End.eigenspace (h.linearizedReturn hT hp) 1).map (α.kerDistribution p).subtype ⊔
        (ℝ ∙ α.characteristicVectorField ω p) := by
  set D : End ℝ (TangentSpace I p) :=
    (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap
  have hR : D (α.characteristicVectorField ω p) = α.characteristicVectorField ω p :=
    h.mfderiv_flowOf_characteristicVectorField_self hT hp
  refine le_antisymm (fun v hv ↦ ?_) (sup_le ?_ ?_)
  · -- Split `v = u + c R(p)` along `T_p M = ξ_p ⊕ ℝ R(p)`; then `D u = u`.
    have hv' : v ∈ α.kerDistribution p ⊔ (ℝ ∙ α.characteristicVectorField ω p) := by
      rw [(isCompl_kerDistribution_span_characteristicVectorField (h.isContact p)).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [End.mem_eigenspace_iff, one_smul, map_add, map_smul, hR] at hv
    refine Submodule.add_mem_sup ⟨⟨u, hu⟩, ?_, rfl⟩
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
    rw [SetLike.mem_coe, End.mem_eigenspace_iff, one_smul]
    exact Subtype.ext ((h.coe_linearizedReturn_apply hT hp ⟨u, hu⟩).trans (add_right_cancel hv))
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff, one_smul] at hu
    rw [End.mem_eigenspace_iff, one_smul]
    exact (h.coe_linearizedReturn_apply hT hp u).symm.trans (congrArg Subtype.val hu)
  · rw [Submodule.span_singleton_le_iff_mem, End.mem_eigenspace_iff, one_smul]
    exact hR

/-- The characteristic vector field is fixed by the monodromy: it lies in its eigenspace for
`1`. -/
theorem characteristicVectorField_mem_eigenspace_mfderiv_flowOf :
    α.characteristicVectorField ω p ∈
      End.eigenspace (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap 1 := by
  rw [h.eigenspace_mfderiv_flowOf_one hT hp]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- **Dimension of the eigenspace of the monodromy for `1`**: one more than that of the
linearized return map, the extra direction being `R(p)`. -/
theorem finrank_eigenspace_mfderiv_flowOf_one :
    finrank ℝ
        (End.eigenspace (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap 1) =
      finrank ℝ (End.eigenspace (h.linearizedReturn hT hp) 1) + 1 := by
  have hcompl := isCompl_kerDistribution_span_characteristicVectorField (h.isContact p)
  have hdisj : (End.eigenspace (h.linearizedReturn hT hp) 1).map (α.kerDistribution p).subtype ⊓
      (ℝ ∙ α.characteristicVectorField ω p) = ⊥ :=
    (hcompl.disjoint.mono_left (Submodule.map_subtype_le _ _)).eq_bot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    ((End.eigenspace (h.linearizedReturn hT hp) 1).map (α.kerDistribution p).subtype)
    (ℝ ∙ α.characteristicVectorField ω p)
  rw [hdisj, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
    finrank_span_singleton (characteristicVectorField_ne_zero (h.isContact p))] at hsum
  rw [h.eigenspace_mfderiv_flowOf_one hT hp, hsum]

/-- **Nondegeneracy through the monodromy.** At a point returning to itself at time `T`, the
eigenspace of the monodromy for `1` is the line of `R(p)` exactly when `1` is not an eigenvalue of
the linearized return map. -/
theorem eigenspace_mfderiv_flowOf_one_eq_span_iff :
    End.eigenspace (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap 1 =
        (ℝ ∙ α.characteristicVectorField ω p) ↔
      ¬(h.linearizedReturn hT hp).HasEigenvalue 1 := by
  rw [End.hasEigenvalue_iff, not_not, h.eigenspace_mfderiv_flowOf_one hT hp]
  refine ⟨fun heq ↦ (Submodule.eq_bot_iff _).2 fun u hu ↦ Subtype.ext ?_, fun hbot ↦ ?_⟩
  · have hR : (u : TangentSpace I p) ∈ ℝ ∙ α.characteristicVectorField ω p :=
      heq ▸ Submodule.mem_sup_left ⟨u, hu, rfl⟩
    exact Submodule.disjoint_def.1
      (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p)).disjoint _
      u.property hR
  · rw [hbot, Submodule.map_bot, bot_sup_eq]

end Monodromy

/-! ### Closed orbits of the complete flow -/

section Complete

include h

/-- The time-`T` map of the complete characteristic flow is the local flow at time `T`. -/
theorem characteristicFlow_eq_flowOf (T : ℝ) :
    (h.characteristicFlow hc T : M → M) = flowOf (α.characteristicVectorField ω) T :=
  funext (h.characteristicFlow_apply hc T)

/-- At a `T`-periodic point of the complete characteristic flow, `R` lies in the eigenspace of the
monodromy for `1`. -/
theorem characteristicVectorField_mem_eigenspace_mfderiv_characteristicFlow {T : ℝ} {x : M}
    (hx : h.characteristicFlow hc T x = x) :
    α.characteristicVectorField ω x ∈
      End.eigenspace (mfderiv I I (h.characteristicFlow hc T) x).toLinearMap 1 := by
  rw [h.characteristicFlow_eq_flowOf hc]
  exact h.characteristicVectorField_mem_eigenspace_mfderiv_flowOf (hc.mem_flowDomain T x)
    ((h.characteristicFlow_apply hc T x).symm.trans hx)

/-- A closed orbit is **nondegenerate exactly when the eigenspace of its monodromy for `1` is the
line of `R`**: at the base point of a periodic trajectory, the vectors fixed by the differential of
the time-period map are the multiples of the characteristic vector field. -/
theorem isNondegenerateOrbit_mk_iff_eigenspace_eq_span
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk γ) ↔
      End.eigenspace (mfderiv I I (h.characteristicFlow hc γ.period) γ.point).toLinearMap 1 =
        (ℝ ∙ α.characteristicVectorField ω γ.point) := by
  rw [isNondegenerateOrbit_mk_iff, periodicLinearizedReturn_def, h.characteristicFlow_eq_flowOf hc,
    h.eigenspace_mfderiv_flowOf_one_eq_span_iff]

end Complete

/-! ### Morse–Bott submanifolds of periodic points -/

section Submanifold

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {n : WithTop ℕ∞}

/-- A smooth embedding `i : S → M` is a **Morse–Bott submanifold of `T`-periodic points** of the
characteristic flow `φ` when every point of its image is fixed by `φ_T`, the image of its
differential at every point is the eigenspace of the monodromy `dφ_T` for the eigenvalue `1`, and
the rank of the pulled-back two-form `i^* ω` is locally constant on `S`. -/
structure IsMorseBottPeriodSubmanifold (T : ℝ) (i : SmoothEmbedding J I n S M) : Prop where
  /-- Every point of the image is `T`-periodic. -/
  apply_eq (s : S) : h.characteristicFlow hc T (i s) = i s
  /-- The tangent spaces are the eigenspaces of the monodromy for `1`. -/
  range_mfderiv (s : S) : LinearMap.range (mfderiv J I i s).toLinearMap =
    End.eigenspace (mfderiv I I (h.characteristicFlow hc T) (i s)).toLinearMap 1
  /-- The pulled-back form `i^* ω` has locally constant rank. -/
  isLocallyConstant_finrank_range : IsLocallyConstant fun s ↦
    finrank ℝ (LinearMap.range ((ω.bilinFormAt (i s)).compl₁₂ (mfderiv J I i s).toLinearMap
      (mfderiv J I i s).toLinearMap))

namespace IsMorseBottPeriodSubmanifold

variable {h hc} {T : ℝ} {i : SmoothEmbedding J I n S M}

/-- The local characteristic flow returns the points of a Morse–Bott submanifold of `T`-periodic
points to themselves at time `T`. -/
theorem flowOf_apply_eq (hi : h.IsMorseBottPeriodSubmanifold hc T i) (s : S) :
    flowOf (α.characteristicVectorField ω) T (i s) = i s := by
  rw [← h.characteristicFlow_apply hc]
  exact hi.apply_eq s

/-- The tangent spaces of a Morse–Bott submanifold of `T`-periodic points are the eigenspaces for
`1` of the linearized return maps on `ξ`, plus the line of `R`. -/
theorem range_mfderiv_eq_sup (hi : h.IsMorseBottPeriodSubmanifold hc T i) (s : S) :
    LinearMap.range (mfderiv J I i s).toLinearMap =
      (End.eigenspace (h.linearizedReturn (hc.mem_flowDomain T (i s)) (hi.flowOf_apply_eq s))
          1).map (α.kerDistribution (i s)).subtype ⊔
        (ℝ ∙ α.characteristicVectorField ω (i s)) := by
  rw [hi.range_mfderiv s, h.characteristicFlow_eq_flowOf hc, h.eigenspace_mfderiv_flowOf_one]

/-- **The characteristic vector field is tangent to a Morse–Bott submanifold of periodic
points.** -/
theorem characteristicVectorField_mem_range_mfderiv (hi : h.IsMorseBottPeriodSubmanifold hc T i)
    (s : S) :
    α.characteristicVectorField ω (i s) ∈ LinearMap.range (mfderiv J I i s).toLinearMap := by
  rw [hi.range_mfderiv s, h.characteristicFlow_eq_flowOf hc]
  exact h.characteristicVectorField_mem_eigenspace_mfderiv_flowOf (hc.mem_flowDomain T (i s))
    (hi.flowOf_apply_eq s)

/-- **Dimension of a Morse–Bott submanifold of periodic points.** Its dimension is one more than
that of the eigenspace for `1` of the linearized return map at any of its points. -/
theorem finrank_eq_finrank_eigenspace_add_one
    (hi : h.IsMorseBottPeriodSubmanifold hc T i) (hn : n ≠ 0) (s : S) :
    finrank ℝ E' =
      finrank ℝ (End.eigenspace
        (h.linearizedReturn (hc.mem_flowDomain T (i s)) (hi.flowOf_apply_eq s)) 1) + 1 := by
  have hinj : Injective (mfderiv J I i s).toLinearMap := i.isImmersion.mfderiv_injective hn s
  rw [← h.finrank_eigenspace_mfderiv_flowOf_one (hc.mem_flowDomain T (i s))
    (hi.flowOf_apply_eq s), ← h.characteristicFlow_eq_flowOf hc, ← hi.range_mfderiv s,
    LinearMap.finrank_range_of_inj hinj]
  -- The tangent space `TangentSpace J s` is the model space `E'` by definition.
  rfl

/-- A Morse–Bott submanifold of periodic points has positive dimension: it contains the orbits
of its points. -/
theorem finrank_pos (hi : h.IsMorseBottPeriodSubmanifold hc T i)
    (hn : n ≠ 0) (s : S) : 0 < finrank ℝ E' := by
  rw [hi.finrank_eq_finrank_eigenspace_add_one hn s]
  exact Nat.succ_pos _

/-- The eigenspace of the monodromy for `1` at a point of a Morse–Bott submanifold of
`T`-periodic points has the dimension of the submanifold. -/
theorem finrank_eigenspace_mfderiv_characteristicFlow_one
    (hi : h.IsMorseBottPeriodSubmanifold hc T i) (hn : n ≠ 0) {x : M} (hx : x ∈ range i) :
    finrank ℝ (End.eigenspace (mfderiv I I (h.characteristicFlow hc T) x).toLinearMap 1) =
      finrank ℝ E' := by
  obtain ⟨s, rfl⟩ := hx
  rw [← hi.range_mfderiv s,
    LinearMap.finrank_range_of_inj (i.isImmersion.mfderiv_injective hn s)]
  -- The tangent space `TangentSpace J s` is the model space `E'` by definition.
  rfl

/-- **Nondegenerate orbits on a Morse–Bott submanifold.** A closed orbit of period `T` through a
point of a Morse–Bott submanifold of `T`-periodic points is nondegenerate exactly when the
submanifold is one-dimensional. -/
theorem isNondegenerateOrbit_mk_iff_finrank_eq_one
    (hi : h.IsMorseBottPeriodSubmanifold hc T i) (hn : n ≠ 0)
    {γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)} (hγT : γ.period = T)
    (hγ : γ.point ∈ range i) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk γ) ↔ finrank ℝ E' = 1 := by
  subst hγT
  have hR := characteristicVectorField_ne_zero (h.isContact γ.point)
  rw [h.isNondegenerateOrbit_mk_iff_eigenspace_eq_span hc,
    ← hi.finrank_eigenspace_mfderiv_characteristicFlow_one hn hγ]
  refine ⟨fun heq ↦ by rw [heq, finrank_span_singleton hR], fun h1 ↦ ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_span_singleton hR, h1])).symm
  rw [Submodule.span_singleton_le_iff_mem]
  exact h.characteristicVectorField_mem_eigenspace_mfderiv_characteristicFlow hc γ.apply_period

end IsMorseBottPeriodSubmanifold

end Submanifold

/-! ### Morse–Bott families of periodic points -/

section Family

variable {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)]
  [∀ a, NormedSpace ℝ (E' a)] {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)]
  {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)} {S : ι → Type*} [∀ a, TopologicalSpace (S a)]
  [∀ a, ChartedSpace (H' a) (S a)] {n : WithTop ℕ∞}

/-- A family of smooth embeddings `i a : S a → M`, each modelled on its own space, **exhibits the
set of `T`-periodic points of the characteristic flow as a Morse–Bott submanifold** when each
`i a` is a Morse–Bott submanifold of `T`-periodic points whose source is a nonempty manifold
without boundary, and the images of the `i a` are exactly the connected components of the set of
fixed points of `φ_T`, each occurring for exactly one index. -/
structure IsMorseBottPeriodFamily (T : ℝ) (i : ∀ a, SmoothEmbedding (J a) I n (S a) M) :
    Prop where
  /-- Each piece is a Morse–Bott submanifold of `T`-periodic points. -/
  isMorseBottPeriodSubmanifold (a : ι) : h.IsMorseBottPeriodSubmanifold hc T (i a)
  /-- Each piece is nonempty. -/
  nonempty (a : ι) : Nonempty (S a)
  /-- Each piece is a manifold without boundary. -/
  boundarylessManifold (a : ι) : BoundarylessManifold (J a) (S a)
  /-- The image of each piece is the connected component of the set of `T`-periodic points
  through any of its points. -/
  range_eq_connectedComponentIn (a : ι) (s : S a) :
    range (i a) = connectedComponentIn (fixedPoints (h.characteristicFlow hc T)) (i a s)
  /-- Distinct indices give distinct pieces. -/
  range_injective : Injective fun a ↦ range (i a)
  /-- Every `T`-periodic point lies on some piece. -/
  fixedPoints_subset_iUnion_range : fixedPoints (h.characteristicFlow hc T) ⊆ ⋃ a, range (i a)

namespace IsMorseBottPeriodFamily

variable {h hc} {T : ℝ} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M}

/-- The pieces cover exactly the set of `T`-periodic points. -/
theorem iUnion_range (hi : h.IsMorseBottPeriodFamily hc T i) :
    ⋃ a, range (i a) = fixedPoints (h.characteristicFlow hc T) := by
  refine (iUnion_subset fun a ↦ ?_).antisymm hi.fixedPoints_subset_iUnion_range
  rintro _ ⟨s, rfl⟩
  exact (hi.isMorseBottPeriodSubmanifold a).apply_eq s

/-- Each piece is closed, as a connected component of the closed set of `T`-periodic points. -/
theorem isClosed_range (hi : h.IsMorseBottPeriodFamily hc T i) (a : ι) :
    _root_.IsClosed (range (i a)) := by
  obtain ⟨s⟩ := hi.nonempty a
  rw [hi.range_eq_connectedComponentIn a s]
  exact (isClosed_fixedPoints ((h.characteristicFlow hc).continuous_toFun T)).connectedComponentIn

/-- Distinct pieces are disjoint. -/
theorem pairwise_disjoint_range (hi : h.IsMorseBottPeriodFamily hc T i) :
    Pairwise (Disjoint on fun a ↦ range (i a)) := by
  intro a b hab
  refine disjoint_left.2 fun x hxa hxb ↦ hab (hi.range_injective ?_)
  obtain ⟨s, rfl⟩ := hxa
  obtain ⟨s', hs'⟩ := hxb
  dsimp only
  rw [hi.range_eq_connectedComponentIn a s, hi.range_eq_connectedComponentIn b s', hs']

/-- **The pieces are invariant under the characteristic flow.** The orbit of a `T`-periodic point
consists of `T`-periodic points and is connected, so it stays in the piece through the point. -/
theorem characteristicFlow_mem_range (hi : h.IsMorseBottPeriodFamily hc T i) (a : ι) (s : S a)
    (t : ℝ) : h.characteristicFlow hc t (i a s) ∈ range (i a) := by
  set φ := h.characteristicFlow hc
  have horbit : range (fun τ : ℝ ↦ φ τ (i a s)) ⊆ fixedPoints (φ T) := by
    rintro _ ⟨τ, rfl⟩
    rw [mem_fixedPoints_iff, ← Flow.map_add, add_comm, Flow.map_add,
      (hi.isMorseBottPeriodSubmanifold a).apply_eq s]
  have hconn : IsPreconnected (range fun τ : ℝ ↦ φ τ (i a s)) :=
    isPreconnected_range (φ.continuous continuous_id continuous_const)
  rw [hi.range_eq_connectedComponentIn a s]
  exact hconn.subset_connectedComponentIn ⟨0, φ.map_zero_apply _⟩ horbit ⟨t, rfl⟩

end IsMorseBottPeriodFamily

end Family

end TauCeti.SmoothForm.IsStableHamiltonian

/-! ### The circle -/

namespace AddCircle

open TauCeti TauCeti.SmoothForm

variable (p : ℝ) [Fact (0 < p)]

/-- The characteristic flow of the contact form `dt` on `AddCircle p`, with `ω = d(dt)`, is the
translation flow. -/
theorem characteristicFlow_timeForm
    (hc : IsCompleteVectorField
      ((timeForm p).characteristicVectorField (mextDerivₗ 𝓘(ℝ) 1 (timeForm p)))) :
    (isContactForm_timeForm p).isStableHamiltonian.characteristicFlow hc = translationFlow p :=
  reebFlow_timeForm p (characteristicVectorField_mextDerivₗ (timeForm p) ▸ hc)

/-- **The circle as a Morse–Bott family.** On `AddCircle p` with the contact form `dt`, every point
is `T`-periodic for `T ∈ p ℤ`, and the identity of the circle exhibits the set of `T`-periodic
points as a Morse–Bott submanifold with a single piece. -/
theorem isMorseBottPeriodFamily_timeForm
    (hc : IsCompleteVectorField
      ((timeForm p).characteristicVectorField (mextDerivₗ 𝓘(ℝ) 1 (timeForm p))))
    {T : ℝ} (hT : T ∈ AddSubgroup.zmultiples p) {n : WithTop ℕ∞} :
    (isContactForm_timeForm p).isStableHamiltonian.IsMorseBottPeriodFamily hc T
      (fun _ : Unit ↦ (SmoothEmbedding.id : SmoothEmbedding 𝓘(ℝ) 𝓘(ℝ) n (AddCircle p) _)) := by
  have hfix (x : AddCircle p) :
      (isContactForm_timeForm p).isStableHamiltonian.characteristicFlow hc T x = x := by
    rw [characteristicFlow_timeForm, translationFlow_apply_eq_self_iff]
    exact hT
  have hid : ((isContactForm_timeForm p).isStableHamiltonian.characteristicFlow hc T :
      AddCircle p → AddCircle p) = id :=
    funext hfix
  have hfixed : fixedPoints
      ((isContactForm_timeForm p).isStableHamiltonian.characteristicFlow hc T) = univ :=
    eq_univ_of_forall hfix
  refine ⟨fun _ ↦ ⟨fun x ↦ by simpa using hfix x, fun x ↦ ?_, ?_⟩,
    fun _ ↦ ⟨0⟩, fun _ ↦ inferInstance, fun _ x ↦ ?_, fun _ _ _ ↦ rfl,
    fun x _ ↦ mem_iUnion.2 ⟨(), x, by simp⟩⟩
  · -- Both the differential of the identity and the monodromy are the identity.
    rw [hid, SmoothEmbedding.coe_id, mfderiv_id, mfderiv_id]
    refine (eq_top_iff.2 fun v _ ↦ ⟨v, rfl⟩).trans (eq_top_iff.2 fun v _ ↦ ?_).symm
    exact End.mem_eigenspace_iff.2 (one_smul ℝ v).symm
  · -- `ω = d(dt)` vanishes, so the pulled-back form is zero.
    have hzero : mextDerivₗ 𝓘(ℝ) 1 (timeForm p) = 0 :=
      (isClosed_iff_mextDerivₗ_eq_zero _).1 (isClosed_timeForm p)
    convert IsLocallyConstant.const (0 : ℕ) with x
    rw [hzero, LinearMap.range_eq_bot.2, finrank_bot]
    · rfl
    · refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      rw [LinearMap.compl₁₂_apply, bilinFormAt_apply]
      simp [SmoothBundleForm.eval₂_apply]
  · rw [hfixed, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
      SmoothEmbedding.coe_id, range_id]

end AddCircle
