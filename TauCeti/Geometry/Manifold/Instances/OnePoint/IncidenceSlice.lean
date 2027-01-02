/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Geometry.Manifold.Instances.OnePoint.UnparametrizedMap
import TauCeti.Topology.Algebra.GroupAction.SliceChart
import TauCeti.Topology.Algebra.ProperAction.TransverseSlice

/-!
# Slices for reparametrizations of the projective line by three incidence conditions

The group `PSL(2, 𝕜)` of Möbius transformations acts on the nonconstant maps `u : OnePoint 𝕜 → X`
by `g • u = u ∘ g⁻¹`. This file constructs slices for this action on an invariant set `A` of maps,
such as a space of pseudoholomorphic spheres. Fix three distinct points `b 0, b 1, b 2` of the
projective line and subsets `H 0, H 1, H 2` of `X` with `u (b i) ∈ H i`. The slice through `u`
consists of the maps `v ∈ A` near `u` with `v (b i) ∈ H i` for all `i`.

This is a slice when, for `v ∈ A` near `u`, the preimage `v⁻¹(H i)` near `b i` is a single point
`ζ i v` depending continuously on `v`. That is the case when `H i` has codimension two and `u` is
transverse to it at `b i`, if the topology of `A` controls first derivatives. Indeed the unique
Möbius transformation `γ v` carrying the points `ζ i v` to the points `b i` depends continuously on
`v`, because `PSL(2, 𝕜)` is homeomorphic to the space of triples of distinct points
(`OnePoint.pslHomeomorphDistinctTriples`), and `γ v • v` satisfies the three conditions. If `v` and
`g • v` both satisfy them and `g` is close to `1`, then `g⁻¹ • b i = ζ i v = b i` for all `i`, so
`g = 1`. Since the action is proper, the slice is a chart of the orbit space `A / PSL(2, 𝕜)`
(`ProperSMul.exists_isOpen_forall_smul_mem_eq_one`,
`TauCeti.MulAction.isOpenEmbedding_quotientMk_of_gauge`).

The same slice charts the orbit space of pairs `(v, z)` of a map and a marked point: near `[u]` it
is the product of the slice with the projective line.

## Main results

* `OnePoint.exists_isOpen_gauge_of_incidence`: the continuous gauge `γ` near `u`.
* `OnePoint.exists_isOpen_isOpenEmbedding_quotientMk_of_incidence`: the slice is a chart of a set
  of unparametrized maps, and its product with the projective line is a chart of the set of
  one-marked unparametrized maps over it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012 (the moduli spaces of unparametrized and
  marked spheres).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, Section 4.2.1 (slices for proper group actions).
-/

public section

open Function Set Topology
open TauCeti (NonconstantMap UnparametrizedMap MarkedUnparametrizedMap)
open scoped MatrixGroups

namespace OnePoint

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]
  [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]

/-- **The gauge of three incidence conditions.** Let `u` be a map of trivial stabilizer in a set `A`
of nonconstant maps `OnePoint 𝕜 → X`, let `b` be a triple of distinct points and let `H i ⊆ X`.
Suppose that for `v ∈ A` near `u` the set `v⁻¹(H i)` has exactly one point `ζ v` near `b i`, which
depends continuously on `v` and is `b i` for `v = u`. Then on a neighbourhood `V` of `u` in `A`
there is a continuous choice `γ v` of Möbius transformations such that `γ v • v` maps every `b i`
into `H i`. If `v ∈ V` maps every `b i` into `H i`, then `γ v = 1`, and `g = 1` is the only Möbius
transformation for which `g • v` is again such a map in `V`. -/
theorem exists_isOpen_gauge_of_incidence {A : Set (NonconstantMap (OnePoint 𝕜) X)}
    {u : NonconstantMap (OnePoint 𝕜) X} (hfree : MulAction.stabilizer PSL(2, 𝕜) u = ⊥) (hu : u ∈ A)
    (b : distinctTriples 𝕜) {H : Fin 3 → Set X}
    (hH : ∀ i, ∃ ζ : NonconstantMap (OnePoint 𝕜) X → OnePoint 𝕜, ∃ U ∈ 𝓝[A] u,
      ∃ O ∈ 𝓝 ((b : Fin 3 → OnePoint 𝕜) i), ζ u = (b : Fin 3 → OnePoint 𝕜) i ∧ ContinuousOn ζ U ∧
        ∀ v ∈ U, v (ζ v) ∈ H i ∧ ∀ z ∈ O, v z ∈ H i → z = ζ v) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ ∃ γ : NonconstantMap (OnePoint 𝕜) X → PSL(2, 𝕜),
      ContinuousOn γ (V ∩ A) ∧
      (∀ v ∈ V ∩ A, ∀ i, (γ v • v) ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i) ∧
      ∀ v ∈ V ∩ {v | ∀ i, v ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i} ∩ A, γ v = 1 ∧
        ∀ g : PSL(2, 𝕜), g • v ∈ V ∩ {v | ∀ i, v ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i} → g = 1 := by
  choose ζ U hU O hO hζu hζc hζ using hH
  -- For `v` near `u` the points `ζ i v` are distinct, and `σ v` carries the points `b i` to them.
  let p (v : NonconstantMap (OnePoint 𝕜) X) (i : Fin 3) : OnePoint 𝕜 := ζ i v
  have hpc : ContinuousOn p (⋂ i, U i) :=
    continuousOn_pi.2 fun i ↦ (hζc i).mono (iInter_subset U i)
  have hUi : ⋂ i, U i ∈ 𝓝[A] u := Filter.iInter_mem.2 hU
  have hpu : p u = b := funext hζu
  have hU' : (⋂ i, U i) ∩ p ⁻¹' distinctTriples 𝕜 ∈ 𝓝[A] u := by
    refine Filter.inter_mem hUi (((hpc u (mem_of_mem_nhdsWithin hu hUi)).mono_of_mem_nhdsWithin
      hUi).preimage_mem_nhdsWithin ((distinctTriples 𝕜).isOpen.mem_nhds ?_))
    exact hpu ▸ b.property
  have hex (v : NonconstantMap (OnePoint 𝕜) X) : ∃ g : PSL(2, 𝕜), ∀ h : p v ∈ distinctTriples 𝕜,
      g = (pslHomeomorphDistinctTriples b).symm ⟨p v, h⟩ := by
    by_cases h : p v ∈ distinctTriples 𝕜
    · exact ⟨(pslHomeomorphDistinctTriples b).symm ⟨p v, h⟩, fun _ ↦ rfl⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  choose σ hσ using hex
  have hσb {v} (hv : p v ∈ distinctTriples 𝕜) (i : Fin 3) :
      σ v • (b : Fin 3 → OnePoint 𝕜) i = ζ i v := by
    rw [hσ v hv, pslHomeomorphDistinctTriples_symm_smul]
  have hone {g : PSL(2, 𝕜)} (hg : ∀ i, g • (b : Fin 3 → OnePoint 𝕜) i = (b : Fin 3 → _) i) :
      g = 1 := by
    rw [← (pslHomeomorphDistinctTriples_symm_eq_iff b b g).2 hg]
    exact (pslHomeomorphDistinctTriples_symm_eq_iff b b 1).2 fun i ↦ one_smul _ _
  have hσc : ContinuousOn σ ((⋂ i, U i) ∩ p ⁻¹' distinctTriples 𝕜) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_psl_smul_eq b (continuousOn_iff_continuous_domRestrict.1
      (hpc.mono inter_subset_left)) fun v i ↦ hσb v.property.2 i
  -- Möbius transformations near `1` keep the points `b i` in the neighbourhoods `O i`.
  have hN : {g : PSL(2, 𝕜) | ∀ i, g⁻¹ • (b : Fin 3 → OnePoint 𝕜) i ∈ O i} ∈ 𝓝 1 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have h : Continuous fun g : PSL(2, 𝕜) ↦ g⁻¹ • (b : Fin 3 → OnePoint 𝕜) i := by fun_prop
    exact h.continuousAt.preimage_mem_nhds (by simpa using hO i)
  have hγS {v} (hv : v ∈ (⋂ i, U i) ∩ p ⁻¹' distinctTriples 𝕜) (i : Fin 3) :
      ((σ v)⁻¹ • v) ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i := by
    simpa [hσb hv.2] using (hζ i v (mem_iInter.1 hv.1 i)).1
  obtain ⟨V, hV, huV, hVU, hVone⟩ := ProperSMul.exists_isOpen_forall_smul_mem_eq_one
    (S := {v | ∀ i, v ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i}) (γ := fun v ↦ (σ v)⁻¹) hfree hu hU'
    hσc.inv (inv_eq_one.2 (hone fun i ↦ (hσb (mem_of_mem_nhdsWithin hu hU').2 i).trans (hζu i)))
    (fun v hv ↦ hγS hv) hN fun v hv g hg hvS hgS ↦ inv_eq_one.1 <| hone fun i ↦ by
      -- Both `g⁻¹ • b i` and `b i` are points near `b i` which `v` maps into `H i`.
      have h := (hζ i v (mem_iInter.1 hv.1 i)).2
      exact (h _ (hg i) (hgS i)).trans (h _ (mem_of_mem_nhds (hO i)) (hvS i)).symm
  exact ⟨V, hV, huV, fun v ↦ (σ v)⁻¹, hσc.inv.mono hVU, fun v hv ↦ hγS (hVU hv), hVone⟩

/-- **Slices cut out by three incidence conditions chart the spaces of unparametrized maps.** Let
`𝓜` be a set of unparametrized nonconstant maps `OnePoint 𝕜 → X`, and let `u` be a map of trivial
stabilizer with `[u] ∈ 𝓜`. Let `b` be a triple of distinct points and `H i ⊆ X`, and suppose that
for `v` near `u` with `[v] ∈ 𝓜` the set `v⁻¹(H i)` has exactly one point near `b i`, which depends
continuously on `v` and is `b i` for `v = u`. Then `u` has an open neighbourhood `V` such that
`v ↦ [v]` is an open embedding into `𝓜` of the slice of those `v ∈ V` with `[v] ∈ 𝓜` and
`v (b i) ∈ H i` for all `i`. The same slice charts every set `𝓜'` of one-marked unparametrized maps
over `𝓜`: there `(v, z) ↦ [v, z]` is an open embedding into `𝓜'` of the set of pairs with `v` in the
slice and `[v, z] ∈ 𝓜'`. If `𝓜'` is the full preimage of `𝓜`, this set is the product of the slice
with the projective line. -/
theorem exists_isOpen_isOpenEmbedding_quotientMk_of_incidence
    {𝓜 : Set (UnparametrizedMap PSL(2, 𝕜) (OnePoint 𝕜) X)}
    {𝓜' : Set (MarkedUnparametrizedMap PSL(2, 𝕜) (OnePoint 𝕜) X)}
    (h𝓜' : MapsTo MarkedUnparametrizedMap.forget 𝓜' 𝓜) {u : NonconstantMap (OnePoint 𝕜) X}
    (hfree : MulAction.stabilizer PSL(2, 𝕜) u = ⊥) (hu : Quotient.mk _ u ∈ 𝓜)
    (b : distinctTriples 𝕜) {H : Fin 3 → Set X}
    (hH : ∀ i, ∃ ζ : NonconstantMap (OnePoint 𝕜) X → OnePoint 𝕜,
      ∃ U ∈ 𝓝[{v | Quotient.mk _ v ∈ 𝓜}] u, ∃ O ∈ 𝓝 ((b : Fin 3 → OnePoint 𝕜) i),
        ζ u = (b : Fin 3 → OnePoint 𝕜) i ∧ ContinuousOn ζ U ∧
          ∀ v ∈ U, v (ζ v) ∈ H i ∧ ∀ z ∈ O, v z ∈ H i → z = ζ v) :
    ∃ V : Set (NonconstantMap (OnePoint 𝕜) X), IsOpen V ∧ u ∈ V ∧
      IsOpenEmbedding (fun v : {v : NonconstantMap (OnePoint 𝕜) X | Quotient.mk _ v ∈ 𝓜 ∧
        v ∈ V ∩ {v | ∀ i, v ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i}} ↦
          (⟨Quotient.mk _ v, v.property.1⟩ : 𝓜)) ∧
      IsOpenEmbedding (fun p : {p : NonconstantMap (OnePoint 𝕜) X × OnePoint 𝕜 |
        Quotient.mk _ p ∈ 𝓜' ∧ p.1 ∈ V ∩ {v | ∀ i, v ((b : Fin 3 → OnePoint 𝕜) i) ∈ H i}} ↦
          (⟨Quotient.mk _ p, p.property.1⟩ : 𝓜')) := by
  obtain ⟨V, hV, huV, γ, hγ, hγS, hone⟩ := exists_isOpen_gauge_of_incidence hfree hu b hH
  exact ⟨V, hV, huV,
    TauCeti.MulAction.isOpenEmbedding_quotientMk_of_gauge hV hγ hγS hone continuous_id
      (fun _ _ ↦ rfl) fun _ h ↦ h,
    TauCeti.MulAction.isOpenEmbedding_quotientMk_of_gauge hV hγ hγS hone continuous_fst
      (fun _ _ ↦ rfl) fun ⟨_, _⟩ h ↦ by
        have := h𝓜' h
        rw [MarkedUnparametrizedMap.forget_mk] at this
        exact this⟩

end OnePoint
