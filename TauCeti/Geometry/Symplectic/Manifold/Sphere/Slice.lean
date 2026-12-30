/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Moduli
import TauCeti.Geometry.Manifold.Instances.OnePoint.IncidenceSlice
import TauCeti.Geometry.Symplectic.JHolomorphic.TransverseIncidence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Slices for the reparametrization of pseudoholomorphic spheres

Let `𝓜` be a space of unparametrized pseudoholomorphic spheres in an almost complex manifold
`(M, J)`: a set of `PSL(2, ℂ)`-orbits of nonconstant smooth `J`-holomorphic maps
`u : OnePoint ℂ → M`, with the topology induced from the compact-open topology. This file constructs
charts of `𝓜` by slices of the reparametrization action. The slice through `u` is cut out by
incidence conditions of codimension two at three distinct points `b 0`, `b 1`, `b 2` of the sphere:
it consists of the spheres `v` near `u` with

`ρ i (v (b i)) = ρ i (u (b i))` for `i = 0, 1, 2`,

where `ρ i` is a function near `u (b i)` with values in a real vector space such that the derivative
of `ρ i ∘ u` at `b i` is bijective. So the level set of `ρ i` through `u (b i)` is a submanifold of
codimension two, transverse to `u` at `b i`.

If `u` has trivial stabilizer, then `v ↦ [v]` is an open embedding of the slice into `𝓜`, and
`(v, z) ↦ [v, z]` is an open embedding of the product of the slice with the sphere into the space of
one-marked spheres over `𝓜` (`TauCeti.exists_isOpen_isOpenEmbedding_quotientMk_sphere`). A simple
sphere has trivial stabilizer, and it is immersed at all but finitely many points, so it has such
slices for a suitable triple `b` and suitable functions `ρ i`
(`TauCeti.IsSimpleSphere.stabilizer_eq_bot`,
`TauCeti.IsSimpleSphere.exists_distinctTriples_bijective_mfderiv`). In particular the moduli space
`ω.areaSphereModuli J a` of spheres of given area and the one-marked moduli space
`ω.areaMarkedSphereModuli J a` have such charts at every simple sphere
(`TauCeti.SmoothTwoForm.exists_isOpen_isOpenEmbedding_quotientMk_areaSphereModuli`).

The slices consist of smooth maps with the compact-open topology, and no transversality of the
linearized Cauchy–Riemann operator is assumed. The statement is topological: the reparametrization
action on a Sobolev space of maps is continuous but not differentiable, and only its continuity and
properness are used. At a sphere where the linearized operator is onto, a smooth structure on the
slice comes from the description of the nearby `J`-holomorphic maps by the implicit function
theorem, which is not part of this file.

The conditions determine the reparametrization because nearby pseudoholomorphic spheres in the
compact-open topology are close in `C¹`
(`TauCeti.exists_continuousOn_apply_eq_iff_of_isPseudoholomorphic`,
`OnePoint.exists_isOpen_isOpenEmbedding_quotientMk_of_incidence`).

## Main results

* `TauCeti.exists_isOpen_isOpenEmbedding_quotientMk_sphere`: slices cut out by three transverse
  conditions of codimension two chart spaces of unparametrized and one-marked pseudoholomorphic
  spheres.
* `TauCeti.IsSimpleSphere.stabilizer_eq_bot`: simple spheres have trivial stabilizer under
  reparametrization.
* `TauCeti.IsSimpleSphere.exists_distinctTriples_bijective_mfderiv`: a simple pseudoholomorphic
  sphere is transverse to such conditions at three points.
* `TauCeti.SmoothTwoForm.exists_isOpen_isOpenEmbedding_quotientMk_areaSphereModuli`: charts of the
  moduli spaces of spheres of given area at a simple sphere.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012 (the moduli spaces of unparametrized and marked simple spheres).
-/

public section

open Filter Function OnePoint Set Topology
open scoped Manifold MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-- A continuous simple sphere with values in a Hausdorff space, as a point of the space of
nonconstant maps, has trivial stabilizer under the reparametrization action. -/
theorem IsSimpleSphere.stabilizer_eq_bot {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : NonconstantMap (OnePoint ℂ) X} (hu : IsSimpleSphere u) :
    MulAction.stabilizer PSL(2, ℂ) u = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦
    hu.eq_one_of_forall_apply_smul_eq (map_continuous u) fun w ↦ ?_
  conv_lhs => rw [← MulAction.mem_stabilizer_iff.1 hg, NonconstantMap.smul_apply_smul]

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {J : SmoothAlmostComplexStructure I M} {u : NonconstantMap (OnePoint ℂ) M}

/-- **Slices for the reparametrization of pseudoholomorphic spheres.** Let `𝓜` be a set of
unparametrized spheres all of whose representatives are smooth and `J`-holomorphic, and let `u` be a
sphere of trivial stabilizer with `[u] ∈ 𝓜`. Let `b` be a triple of distinct points of the sphere
and let `ρ i` be maps to normed spaces, of class `C¹` at `u (b i)`, such that the derivative of
`ρ i ∘ u` at `b i` is bijective. Then `u` has an open neighbourhood `V` such that `v ↦ [v]` is an
open embedding into `𝓜` of the slice of those `v ∈ V` with `[v] ∈ 𝓜` and
`ρ i (v (b i)) = ρ i (u (b i))` for all `i`. The same slice charts every set `𝓜'` of one-marked
unparametrized spheres over `𝓜`, by `(v, z) ↦ [v, z]`. If `𝓜'` is the full preimage of `𝓜`, the
domain of this chart is the product of the slice with the sphere. -/
theorem exists_isOpen_isOpenEmbedding_quotientMk_sphere
    {𝓜 : Set (UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M)}
    {𝓜' : Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M)}
    (h𝓜 : ∀ v : NonconstantMap (OnePoint ℂ) M, Quotient.mk _ v ∈ 𝓜 →
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧ IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J v)
    (h𝓜' : MapsTo MarkedUnparametrizedMap.forget 𝓜' 𝓜) (hu : Quotient.mk _ u ∈ 𝓜)
    (hfree : MulAction.stabilizer PSL(2, ℂ) u = ⊥)
    (b : distinctTriples ℂ) {F : Fin 3 → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {ρ : ∀ i, M → F i}
    (hρ : ∀ i, ContMDiffAt I 𝓘(ℝ, F i) 1 (ρ i) (u ((b : Fin 3 → OnePoint ℂ) i)))
    (hbij : ∀ i, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F i) (ρ i ∘ u) ((b : Fin 3 → OnePoint ℂ) i))) :
    ∃ V : Set (NonconstantMap (OnePoint ℂ) M), IsOpen V ∧ u ∈ V ∧
      IsOpenEmbedding (fun v : {v : NonconstantMap (OnePoint ℂ) M | Quotient.mk _ v ∈ 𝓜 ∧
        v ∈ V ∩ {v | ∀ i,
          ρ i (v ((b : Fin 3 → OnePoint ℂ) i)) = ρ i (u ((b : Fin 3 → OnePoint ℂ) i))}} ↦
            (⟨Quotient.mk _ v, v.property.1⟩ : 𝓜)) ∧
      IsOpenEmbedding (fun p : {p : NonconstantMap (OnePoint ℂ) M × OnePoint ℂ |
        Quotient.mk _ p ∈ 𝓜' ∧
        p.1 ∈ V ∩ {v | ∀ i,
          ρ i (v ((b : Fin 3 → OnePoint ℂ) i)) = ρ i (u ((b : Fin 3 → OnePoint ℂ) i))}} ↦
            (⟨Quotient.mk _ p, p.property.1⟩ : 𝓜')) := by
  refine exists_isOpen_isOpenEmbedding_quotientMk_of_incidence
    (H := fun i ↦ {m | ρ i m = ρ i (u ((b : Fin 3 → OnePoint ℂ) i))}) h𝓜' hfree hu b fun i ↦ ?_
  obtain ⟨ζ, U, hU, O, hO, hζu, hζc, hζ⟩ :=
    exists_continuousOn_apply_eq_iff_of_isPseudoholomorphic (u := u.toContinuousMap)
      (h𝓜 u hu).1 (h𝓜 u hu).2 (hρ i) (hbij i)
  have hc := NonconstantMap.continuous_toContinuousMap (Y := OnePoint ℂ) (X := M)
  have hmaps : MapsTo NonconstantMap.toContinuousMap {v | Quotient.mk _ v ∈ 𝓜}
      {v : C(OnePoint ℂ, M) | ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧
        IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J v} := h𝓜
  exact ⟨ζ ∘ NonconstantMap.toContinuousMap, _,
    (hc.continuousWithinAt.tendsto_nhdsWithin hmaps) hU, O, hO, hζu,
    hζc.comp hc.continuousOn (mapsTo_preimage _ _),
    fun v hv ↦ ⟨((hζ _ hv).2 _ (hζ _ hv).1).2 rfl, fun z hz ↦ ((hζ _ hv).2 z hz).1⟩⟩

omit [TopologicalSpace.MetrizableSpace M] in
/-- **A simple pseudoholomorphic sphere is transverse to codimension-two conditions at three
points.** A smooth simple `J`-holomorphic sphere `u` is immersed at three distinct points `b i`, and
for each there is a map `ρ i` to `ℂ`, smooth at `u (b i)`, such that the derivative of `ρ i ∘ u` at
`b i` is bijective. -/
theorem IsSimpleSphere.exists_distinctTriples_bijective_mfderiv {u : OnePoint ℂ → M}
    (hs : IsSimpleSphere u) (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J u) :
    ∃ (b : distinctTriples ℂ) (ρ : Fin 3 → M → ℂ), ∀ i,
      ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (ρ i) (u ((b : Fin 3 → OnePoint ℂ) i)) ∧
        Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ i ∘ u) ((b : Fin 3 → OnePoint ℂ) i)) := by
  -- The points at which `u` is not immersed are finitely many.
  have hinf : {z | mfderiv 𝓘(ℝ, ℂ) I u z = 0}ᶜ.Infinite :=
    (finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic (hu.of_le (by simp)) hJu
      hs.nonconstant).infinite_compl
  let e := hinf.natEmbedding
  let b : Fin 3 → OnePoint ℂ := fun i ↦ e i
  have hb : Injective b := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  choose ρ hρ using fun i ↦ exists_contMDiffAt_bijective_mfderiv_comp
    ((hu (b i)).mdifferentiableAt (by simp))
    ((hJu.isPseudoholomorphicAt (b i)).injective_mfderiv_iff_ne_zero.2 (e i).property)
  exact ⟨⟨b, mem_distinctTriples.2 hb⟩, ρ, hρ⟩

/-- **Charts of the moduli spaces of spheres of given area at a simple sphere.** Let `ω` be a closed
two-form on a closed manifold and let `u` be a smooth simple `J`-holomorphic sphere of area `a`. For
suitable distinct points `b i` of the sphere and maps `ρ i` to `ℂ`, smooth at `u (b i)`, such that
the derivative of `ρ i ∘ u` at `b i` is bijective, the smooth `J`-holomorphic spheres `v` of area
`a` near `u` with `ρ i (v (b i)) = ρ i (u (b i))` for all `i` form a chart of the moduli space of
unparametrized `J`-holomorphic spheres of area `a`, by `v ↦ [v]`, and the product of this slice with
the sphere is a chart of the one-marked moduli space, by `(v, z) ↦ [v, z]`. -/
theorem SmoothTwoForm.exists_isOpen_isOpenEmbedding_quotientMk_areaSphereModuli [CompactSpace M]
    {ω : SmoothTwoForm I M} (hω : ω.IsClosed) {a : ℝ}
    (hu : Quotient.mk _ u ∈ ω.areaSphereModuli J a) (hs : IsSimpleSphere u) :
    ∃ (b : distinctTriples ℂ) (ρ : Fin 3 → M → ℂ),
      (∀ i, ContMDiffAt I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (ρ i) (u ((b : Fin 3 → OnePoint ℂ) i)) ∧
        Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ i ∘ u) ((b : Fin 3 → OnePoint ℂ) i))) ∧
      ∃ V : Set (NonconstantMap (OnePoint ℂ) M), IsOpen V ∧ u ∈ V ∧
        IsOpenEmbedding (fun v : {v : NonconstantMap (OnePoint ℂ) M |
          Quotient.mk _ v ∈ ω.areaSphereModuli J a ∧
          v ∈ V ∩ {v | ∀ i,
            ρ i (v ((b : Fin 3 → OnePoint ℂ) i)) = ρ i (u ((b : Fin 3 → OnePoint ℂ) i))}} ↦
              (⟨Quotient.mk _ v, v.property.1⟩ : ω.areaSphereModuli J a)) ∧
        IsOpenEmbedding (fun p : {p : NonconstantMap (OnePoint ℂ) M × OnePoint ℂ |
          Quotient.mk _ p ∈ ω.areaMarkedSphereModuli J a ∧
          p.1 ∈ V ∩ {v | ∀ i,
            ρ i (v ((b : Fin 3 → OnePoint ℂ) i)) = ρ i (u ((b : Fin 3 → OnePoint ℂ) i))}} ↦
              (⟨Quotient.mk _ p, p.property.1⟩ : ω.areaMarkedSphereModuli J a)) := by
  have h𝓜 (v : NonconstantMap (OnePoint ℂ) M) (hv : Quotient.mk _ v ∈ ω.areaSphereModuli J a) :=
    (mk_mem_areaSphereModuli_iff hω).1 hv
  obtain ⟨b, ρ, hρ⟩ := hs.exists_distinctTriples_bijective_mfderiv (h𝓜 u hu).1 (h𝓜 u hu).2.1
  exact ⟨b, ρ, hρ, exists_isOpen_isOpenEmbedding_quotientMk_sphere
    (fun v hv ↦ ⟨(h𝓜 v hv).1, (h𝓜 v hv).2.1⟩)
    (fun _ ↦ SmoothTwoForm.forget_mem_areaSphereModuli_iff.2) hu hs.stabilizer_eq_bot b
    (fun i ↦ (hρ i).1.of_le (by simp)) fun i ↦ (hρ i).2⟩

end TauCeti
