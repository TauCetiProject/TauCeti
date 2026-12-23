/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-!
# The stable range of marked nodal curves

Let a connected marked nodal curve be presented by flag-pair data `d` on finitely many compact
connected Riemann surfaces `X i`, with finitely many nodes and marks labelled by `N ⊕ R`. Its dual
graph `TauCeti.NodalGluing.dualGraph`, with the vertices labelled by the genera
`TauCeti.surfaceGenus (X i)`, has the arithmetic genus `pₐ` of the curve. This file shows that

* the curve has finitely many automorphisms exactly when its dual graph is stable
  (`TauCeti.NodalGluing.AuxiliaryAut.finite_iff_isStable_dualGraph`), that is, every component
  satisfies `2 gᵢ - 2 + nᵢ > 0`;
* consequently a curve with finitely many automorphisms lies in the **stable range**
  `2 pₐ - 2 + n > 0`, where `n` counts all marks
  (`TauCeti.NodalGluing.AuxiliaryAut.two_mul_arithmeticGenus_sub_two_add_card_pos`), and so does
  every map constant on the components of such a curve with finite isotropy group
  (`AuxiliaryAut.two_mul_arithmeticGenus_sub_two_add_card_pos_of_finite_isotropy`);
* conversely every pair `(g, n)` in the stable range is the type of a stable curve: the Riemann
  sphere with `g` self-nodes, gluing the points `2k` and `2k + 1` for `k < g`, and `n` marks at
  the points `2g, …, 2g + n - 1` (`TauCeti.NodalGluing.selfNodedSphere`,
  `TauCeti.NodalGluing.selfNodedSphere.marking`). It is connected, has arithmetic genus `g`
  (`TauCeti.NodalGluing.arithmeticGenus_dualGraph_selfNodedSphere`), and its single component
  carries `2g + n` special points, so it has finitely many automorphisms exactly when
  `2g - 2 + n > 0` (`TauCeti.NodalGluing.finite_auxiliaryAut_selfNodedSphere_iff`).

The unstable types are `(0, 0)`, `(0, 1)`, `(0, 2)` and `(1, 0)`: in these no marked nodal curve
has finitely many automorphisms, and no map constant on every component has a finite isotropy
group.

## Main definitions

* `TauCeti.NodalGluing.selfNodedSphere g`: the Riemann sphere with `g` self-nodes.
* `TauCeti.NodalGluing.selfNodedSphere.marking g n`: `n` marks on it, away from the nodes.

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.finite_iff_isStable_dualGraph`: finiteness of automorphisms is
  stability of the dual graph.
* `TauCeti.NodalGluing.AuxiliaryAut.two_mul_arithmeticGenus_sub_two_add_card_pos`: a curve with
  finitely many automorphisms has `2 pₐ - 2 + n > 0`.
* `TauCeti.NodalGluing.exists_finite_auxiliaryAut_iff`: a connected marked nodal curve of
  arithmetic genus `g` with `n` marks and finitely many automorphisms exists exactly when
  `2g - 2 + n > 0`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), 75–109, §1, for stable curves.
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*,
  Grundlehren der mathematischen Wissenschaften 331, Springer, 2011, Chapter X, §3, for stable
  pointed curves and the stable range `2g - 2 + n > 0`.
* J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for stability as finiteness of automorphisms.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

universe u

/-! ### Finiteness of automorphisms and stability of the dual graph -/

namespace AuxiliaryAut

variable {n : ℕ∞ω} {ι Flag : Type u} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ) 1 (X i)] [∀ i, CompactSpace (X i)]
  [∀ i, T2Space (X i)] [∀ i, ConnectedSpace (X i)] [Fintype ι] [DecidableEq ι] [Fintype Flag]
  [DecidableEq Flag] {d : FlagPairData ι Flag X} [ConnectedSpace (GluedCurve d)] {N R : Type*}
  [Fintype N] [Fintype R] {m : Marking d (N ⊕ R)}

/-- **Finiteness of automorphisms is stability of the dual graph.** A connected marked nodal curve
whose normalization components are compact connected Riemann surfaces, with finitely many
components, nodes and marks, has finitely many automorphisms of any regularity `n ≠ 0` exactly
when its dual graph, with the components labelled by their genera, is stable: every component
`X i` of genus `gᵢ` carrying `nᵢ` node branches and marks satisfies `2 gᵢ - 2 + nᵢ > 0`. -/
theorem finite_iff_isStable_dualGraph (hn : n ≠ 0) :
    Finite (AuxiliaryAut 𝓘(ℂ) n m) ↔ (dualGraph (fun i ↦ surfaceGenus (X i)) m).IsStable := by
  rw [finite_iff_forall_eulerChar_lt hn, isStable_dualGraph_iff]
  refine forall_congr' fun i ↦ ?_
  have hχ := RiemannSurface.eulerChar_eq_two_sub_two_mul_genus (X i)
  have hg : RiemannSurface.genus (X i) = surfaceGenus (X i) :=
    RiemannSurface.analyticGenus_eq_genus.symm.trans RiemannSurface.analyticGenus_eq_surfaceGenus
  have hs : m.specialPoints i = Sigma.mk i ⁻¹' (flagPointSet d ∪ range m.point) :=
    Set.ext fun _ ↦ Marking.mem_specialPoints_iff
  rw [hs, hχ, hg]
  omega

/-- **The stable range.** A connected marked nodal curve with compact connected Riemann surfaces
as normalization components and finitely many components, nodes and marks, whose automorphism
group is finite, has arithmetic genus `pₐ` and number of marks `n` with `2 pₐ - 2 + n > 0`. -/
theorem two_mul_arithmeticGenus_sub_two_add_card_pos (hn : n ≠ 0)
    [Finite (AuxiliaryAut 𝓘(ℂ) n m)] :
    0 < 2 * ((dualGraph (fun i ↦ surfaceGenus (X i)) m).arithmeticGenus : ℤ) - 2 +
      Fintype.card (N ⊕ R) :=
  ((finite_iff_isStable_dualGraph hn).mp ‹_›).two_mul_arithmeticGenus_sub_two_add_card_pos

/-- **Maps constant on the components lie in the stable range.** If a map out of the
normalization of a connected marked nodal curve with compact connected Riemann surfaces as
components, and finitely many components, nodes and marks, is constant on every component and has
a finite isotropy group, then the curve has arithmetic genus `pₐ` and number of marks `n` with
`2 pₐ - 2 + n > 0`. -/
theorem two_mul_arithmeticGenus_sub_two_add_card_pos_of_finite_isotropy {Y : Type*}
    {u : (Σ i, X i) → Y} (hn : n ≠ 0) (hu : ∀ i (x y : X i), u ⟨i, x⟩ = u ⟨i, y⟩)
    [Finite (isotropy 𝓘(ℂ) n m u)] :
    0 < 2 * ((dualGraph (fun i ↦ surfaceGenus (X i)) m).arithmeticGenus : ℤ) - 2 +
      Fintype.card (N ⊕ R) :=
  have : Finite (AuxiliaryAut 𝓘(ℂ) n m) :=
    finite_iff.mpr ((finite_isotropy_iff_of_forall_apply_eq hu).mp ‹_›)
  two_mul_arithmeticGenus_sub_two_add_card_pos hn

end AuxiliaryAut

/-! ### The Riemann sphere with `g` self-nodes -/

/-- The point of the Riemann sphere given by a natural number. -/
private def natPoint (k : ℕ) : OnePoint ℂ :=
  ((k : ℂ) : OnePoint ℂ)

private theorem natPoint_injective : Function.Injective natPoint := fun _ _ h ↦
  Nat.cast_injective (OnePoint.coe_injective h)

/-- **The Riemann sphere with `g` self-nodes.** The flag-pair data on the single component
`OnePoint ℂ` gluing the points `2k` and `2k + 1` for every `k < g`: an irreducible rational nodal
curve of arithmetic genus `g` (`TauCeti.NodalGluing.arithmeticGenus_dualGraph_selfNodedSphere`). -/
def selfNodedSphere (g : ℕ) : FlagPairData Unit (Fin g) fun _ ↦ OnePoint ℂ where
  fst _ := ()
  snd _ := ()
  fstPt k := natPoint (2 * (k : ℕ))
  sndPt k := natPoint (2 * (k : ℕ) + 1)
  flagPointOf_injective' := by
    rintro ⟨k, _ | _⟩ ⟨l, _ | _⟩ h <;>
      simp only [flagPointOf_false, flagPointOf_true, Sigma.mk.injEq, heq_eq_eq, true_and,
        natPoint_injective.eq_iff, Prod.mk.injEq, Fin.ext_iff, and_true, and_false,
        Bool.false_eq_true, Bool.true_eq_false] at h ⊢ <;> omega

/-- The first point of the `k`-th flag pair of `selfNodedSphere g` is the point `2k`. -/
@[simp]
theorem selfNodedSphere_fstPoint (g : ℕ) (k : Fin g) :
    fstPoint (selfNodedSphere g) k = ⟨(), ((2 * k : ℕ) : ℂ)⟩ := by
  rw [fstPoint_def]
  rfl

/-- The second point of the `k`-th flag pair of `selfNodedSphere g` is the point `2k + 1`. -/
@[simp]
theorem selfNodedSphere_sndPoint (g : ℕ) (k : Fin g) :
    sndPoint (selfNodedSphere g) k = ⟨(), ((2 * k + 1 : ℕ) : ℂ)⟩ := by
  rw [sndPoint_def]
  rfl

/-- The Riemann sphere with self-nodes is connected. -/
instance (g : ℕ) : ConnectedSpace (GluedCurve (selfNodedSphere g)) :=
  (connectedSpace_gluedCurve_iff _).mpr ⟨inferInstance, fun _ _ ↦ .refl _⟩

/-- **The marks on the Riemann sphere with `g` self-nodes.** The `n` marks at the points
`2g, …, 2g + n - 1`, which are not node branches. -/
def selfNodedSphere.marking (g n : ℕ) : Marking (selfNodedSphere g) (Fin n) where
  point l := ⟨(), natPoint (2 * g + (l : ℕ))⟩
  point_injective l l' h := by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, natPoint_injective.eq_iff] at h
    omega
  point_notMem_flagPointSet l := by
    rw [flagPointSet_eq_range]
    rintro ⟨⟨k, _ | _⟩, h⟩ <;>
      simp only [flagPoint_false, flagPoint_true, selfNodedSphere_fstPoint,
        selfNodedSphere_sndPoint, Sigma.mk.injEq, heq_eq_eq, true_and] at h <;>
      have := Nat.cast_injective (R := ℂ) (OnePoint.coe_injective h) <;> omega

/-- The `l`-th mark of `selfNodedSphere.marking g n` is the point `2g + l`. -/
@[simp]
theorem selfNodedSphere.marking_point (g n : ℕ) (l : Fin n) :
    (selfNodedSphere.marking g n).point l = ⟨(), ((2 * g + l : ℕ) : ℂ)⟩ :=
  (rfl)

/-- **The Riemann sphere with `g` self-nodes has arithmetic genus `g`** more than the genus of its
component: its dual graph has one vertex and `g` loops. -/
@[simp]
theorem arithmeticGenus_dualGraph_selfNodedSphere {g : ℕ} {L : Type*} (gen : Unit → ℕ)
    (m : Marking (selfNodedSphere g) L) : (dualGraph gen m).arithmeticGenus = gen () + g := by
  have h := (dualGraph gen m).arithmeticGenus_add_card_vertex
  simp only [Fintype.card_unit, Fintype.sum_unique, Fintype.card_fin] at h
  have h' : gen default = gen () := rfl
  omega

/-- **Stability of the Riemann sphere with `g` self-nodes.** Marked by `N ⊕ R`, the Riemann sphere
with `g` self-nodes has finitely many automorphisms of any regularity `n ≠ 0` exactly when
`2g - 2 + #(N ⊕ R) > 0`: its single component carries the `2g` node branches and the marks. -/
theorem finite_auxiliaryAut_selfNodedSphere_iff {n : ℕ∞ω} (hn : n ≠ 0) {g : ℕ} {N R : Type*}
    [Fintype N] [Fintype R] (m : Marking (selfNodedSphere g) (N ⊕ R)) :
    Finite (AuxiliaryAut 𝓘(ℂ) n m) ↔ 0 < 2 * (g : ℤ) - 2 + Fintype.card (N ⊕ R) := by
  rw [AuxiliaryAut.finite_iff_isStable_dualGraph hn, DualGraph.isStable_iff,
    Unique.forall_iff, DualGraph.logCanonicalDegree_eq_of_forall_eq _ fun _ ↦ rfl,
    arithmeticGenus_dualGraph_selfNodedSphere,
    RiemannSurface.surfaceGenus_onePoint_complex, zero_add]

/-- **Stable curves exist exactly in the stable range.** There is a connected marked nodal curve
with compact connected Riemann surfaces as components, finitely many components and nodes,
arithmetic genus `g` and `n` ordered marks, with finitely many automorphisms, exactly when
`2g - 2 + n > 0`. For `2g - 2 + n > 0` the Riemann sphere with `g` self-nodes and `n` marks is
one. -/
theorem exists_finite_auxiliaryAut_iff {k : ℕ∞ω} (hk : k ≠ 0) (g n : ℕ) :
    (∃ (ι Flag : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype Flag)
        (_ : DecidableEq Flag) (X : ι → Type) (_ : ∀ i, TopologicalSpace (X i))
        (_ : ∀ i, T2Space (X i)) (_ : ∀ i, ChartedSpace ℂ (X i))
        (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (X i)) (_ : ∀ i, CompactSpace (X i))
        (_ : ∀ i, ConnectedSpace (X i)) (d : FlagPairData ι Flag X)
        (_ : ConnectedSpace (GluedCurve d)) (m : Marking d (Fin n ⊕ Empty)),
        (dualGraph (fun i ↦ surfaceGenus (X i)) m).arithmeticGenus = g ∧
          Finite (AuxiliaryAut 𝓘(ℂ) k m)) ↔
      0 < 2 * (g : ℤ) - 2 + n := by
  constructor
  · rintro ⟨ι, Flag, _, _, _, _, X, _, _, _, _, _, _, d, _, m, rfl, _⟩
    simpa using AuxiliaryAut.two_mul_arithmeticGenus_sub_two_add_card_pos hk (m := m)
  · intro h
    let m := (selfNodedSphere.marking g n).reindex (Equiv.sumEmpty (Fin n) Empty).toEmbedding
    refine ⟨Unit, Fin g, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ OnePoint ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, selfNodedSphere g,
      inferInstance, m, by
        rw [arithmeticGenus_dualGraph_selfNodedSphere, RiemannSurface.surfaceGenus_onePoint_complex,
          zero_add], ?_⟩
    rw [finite_auxiliaryAut_selfNodedSphere_iff hk]
    simpa using h

end TauCeti.NodalGluing
