/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Fundamental chains of the circle and of the interval

The circuit `t ↦ [t p]` of the circle `ℝ / pℤ`, read as a singular `1`-cube
(`AddCircle.circuitGenLoop`), is a cycle of the normalized cubical chains. The cubical–simplicial
comparison carries its class to **minus** the circuit class `AddCircle.fundamentalClass p`
(`AddCircle.singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`): the comparison sends
the cubical Hurewicz class of a loop to its Hurewicz class, which is minus the class of the
singular `1`-simplex it traces. So for `p > 0` it is a fundamental class of the circle
(`AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`):
the circuit is a fundamental cycle of the circle.

The `1`-cube `y ↦ y 0` of the unit interval, whose cubical boundary is `[0] - [1]`, is a
fundamental chain of `[0, 1]` relative to its endpoints: every class of `H₁([0, 1], {0, 1}; ℤ)` it
represents generates the local homology `H₁([0, 1], [0, 1] ∖ {t}; ℤ)` at every interior point `t`
(`TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`). The proof
closes the interval up into the circle `ℝ / ℤ`. The quotient map is an open embedding on
`(0, 1)`, so it identifies the local homology of the interval at `t` with that of the circle at
`[t]`, and it carries the interval to the circuit, whose local classes generate.

## Main definitions

* `AddCircle.circuitGenLoop p`: the circuit `t ↦ [t p]` as a generalized loop of `ℝ / pℤ`.

## Main results

* `AddCircle.singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`: the cubical circuit is
  minus the singular circuit class.
* `AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`:
  for `p > 0` it is a fundamental class of the circle.
* `TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`: the interval
  is a fundamental chain of `[0, 1]` relative to its endpoints.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 (fundamental
  chains of manifolds with corners).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology TopPair TauCeti unitInterval
open scoped Topology.Homotopy

namespace AddCircle

variable (p : ℝ)

/-- The circuit `t ↦ [t p]` of `AddCircle p` as a generalized loop at `0`, that is, as a singular
`1`-cube whose boundary is the base point. -/
def circuitGenLoop : Ω^ (Fin 1) (AddCircle p) ((0 : ℝ) : AddCircle p) :=
  (genLoopEquivOfUnique (Fin 1)).symm (zsmulLoop p 0 1)

@[simp]
theorem circuitGenLoop_apply (y : Fin 1 → I) :
    circuitGenLoop p y = (((y 0 : ℝ) * p : ℝ) : AddCircle p) := by
  simp [circuitGenLoop, genLoopEquivOfUnique, zsmulLoop]

/-- **The cubical circuit is minus the singular circuit class.** The cubical–simplicial comparison
carries the class of the circuit `t ↦ [t p]`, read as a cubical cycle, to minus the circuit class
of `AddCircle p`: the cubical boundary of a `1`-cube `c` is `c(0) - c(1)`, while the simplicial
boundary of a `1`-simplex `σ` is `σ(1) - σ(0)`. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop :
    (singularCubicalHomologyIso ℤ (TopCat.of (AddCircle p)) 1).inv
      (GenLoop.cubicalHurewicz ℤ (circuitGenLoop p)) = -fundamentalClass p := by
  have h := (GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz ℤ (circuitGenLoop p)).trans
    (GenLoop.hurewicz_hom_one_eq_neg_loopClass (circuitGenLoop p))
  rwa [circuitGenLoop, Equiv.apply_symm_apply, ← fundamentalClass_def] at h

/-- **The circuit is a fundamental cycle of the circle.** For `p > 0`, the class of the cubical
circuit `t ↦ [t p]`, read in singular homology, is a fundamental class of `AddCircle p`. -/
theorem isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop
    [Fact (0 < p)] :
    IsFundamentalClass ((singularCubicalHomologyIso ℤ (TopCat.of (AddCircle p)) 1).inv
      (GenLoop.cubicalHurewicz ℤ (circuitGenLoop p))) := by
  rw [singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop]
  exact isFundamentalClass_neg_iff.2 (isFundamentalClass_fundamentalClass p)

end AddCircle

namespace TauCeti

/-- The quotient map `[0, 1] → ℝ / ℤ` identifies only the two endpoints: a point of `(0, 1)` is
the only point of `[0, 1]` with its image. -/
private theorem eq_of_coe_eq_coe_of_mem_Ioo {s t : I} (ht : t ∈ Ioo (0 : I) 1)
    (h : ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))) : s = t := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have hs := s.prop
  have ht' : (0 : ℝ) < t ∧ (t : ℝ) < 1 := ⟨ht.1, ht.2⟩
  have h₁ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hs.2])
  have h₂ : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hs.1])
  have hn0 : n = 0 := by omega
  subst hn0
  exact Subtype.ext (by simpa [sub_eq_zero] using hn.symm)

/-- The quotient map `[0, 1] → ℝ / ℤ` is an open embedding on `(0, 1)`. -/
private theorem isOpenEmbedding_coe_Ioo :
    IsOpenEmbedding fun s : Ioo (0 : I) 1 ↦ (((s : I) : ℝ) : AddCircle (1 : ℝ)) := by
  have hval : IsOpenEmbedding fun s : Ioo (0 : I) 1 ↦ ((s : I) : ℝ) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)) using 1
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨⟨x, hx.1.le, hx.2.le⟩, hx⟩, rfl⟩⟩
    rintro ⟨s, rfl⟩
    exact s.prop
  exact .of_continuous_injective_isOpenMap (by fun_prop)
    (fun s s' hss' ↦ Subtype.ext (eq_of_coe_eq_coe_of_mem_Ioo s'.prop hss'))
    (QuotientAddGroup.isOpenMap_coe.comp hval.isOpenMap)

/-- **The interval is a fundamental chain of `[0, 1]` relative to its endpoints.** Every class
of `H₁([0, 1], {0, 1}; ℤ)` represented by the `1`-cube `y ↦ y 0` of the unit interval generates the
local homology `H₁([0, 1], [0, 1] ∖ {t}; ℤ)` at every point `t` of `(0, 1)`. Here `{0, 1}` is the
complement of `(0, 1)`. -/
theorem span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique
    {μ : ((ofSubset (X := TopCat.of I)
      (range (Subtype.val : Ioo (0 : I) 1 → I))ᶜ).cubicalChainComplex ℤ).homology 1}
    (hμ : (ofSubset (X := TopCat.of I)
      (range (Subtype.val : Ioo (0 : I) 1 → I))ᶜ).IsCubicalRepresentative ℤ
        (NormalizedCubicalChain.ofCube I ℤ (Homeomorph.funUnique (Fin 1) I).toContinuousMap) μ)
    (t : Ioo (0 : I) 1) :
    (ℤ ∙ localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self t)) 1
      ((TopPair.singularCubicalHomologyIso ℤ _ 1).inv.hom μ)) = ⊤ := by
  let q : C(I, AddCircle (1 : ℝ)) := ⟨fun s ↦ ((s : ℝ) : AddCircle (1 : ℝ)), by fun_prop⟩
  let j : Ioo (0 : I) 1 → I := Subtype.val
  have hj : IsOpenEmbedding j := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have h : q ⁻¹' {q (j t)} ⊆ {j t} := fun s hs ↦ eq_of_coe_eq_coe_of_mem_Ioo t.prop hs
  -- The quotient map identifies the local homology of the interval at `t` with that of the circle
  -- at `[t]`.
  have hiso := isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp (ModuleCat.of ℤ ℤ)
    (j := ⟨j, hj.continuous⟩) hj q isOpenEmbedding_coe_Ioo t h 1
  rw [← ModuleCat.span_singleton_apply_eq_top_iff (localHomologyMap (ModuleCat.of ℤ ℤ) q h 1),
    ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap, localHomologyMap_def,
    ← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply]
  have hq : MapsTo (TopCat.ofHom (X := TopCat.of I) (Y := TopCat.of (AddCircle (1 : ℝ))) q)
      (range j)ᶜ {q (j t)}ᶜ := fun s hs hst ↦ hs ⟨t, (h hst).symm⟩
  -- The quotient map carries the interval to the circuit, so the image of `μ` in the local pair of
  -- the circle at `[t]` is the image of the class of the circuit.
  have hc : q.comp (Homeomorph.funUnique (Fin 1) I).toContinuousMap =
      (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1) := by
    ext y
    refine Eq.trans ?_ (AddCircle.circuitGenLoop_apply 1 y).symm
    simp [q]
  have hz := homologyMap_homologyπ_eq_of_isCubicalRepresentative ℤ _
    (GenLoop.cubicalCycle ℤ (AddCircle.circuitGenLoop 1))
    (hμ.map (ofSubsetMap (TopCat.ofHom q) hq)) ?_
  · have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hfund := (isFundamentalClass_iff _).1
      (AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop 1)
        (q (j t))
    convert hfund using 3
    erw [GenLoop.homologyπ_eq_cubicalHurewicz ℤ _ (GenLoop.iCycles_cubicalCycle ℤ _)] at hz
    rw [← hz]
    exact (ModuleCat.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
      (TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv ℤ
        (ofSubset (X := TopCat.of (AddCircle (1 : ℝ))) {q (j t)}ᶜ) 1)
      (GenLoop.cubicalHurewicz ℤ (AddCircle.circuitGenLoop 1))).trans
        (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).symm)
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, sub_eq_zero, ofSubsetMap_fst]
    exact (GenLoop.iCycles_cubicalCycle ℤ _).trans
      ((congrArg (NormalizedCubicalChain.ofCube (AddCircle (1 : ℝ)) ℤ) hc.symm).trans
        (NormalizedCubicalChain.map_ofCube ℤ q _).symm)

end TauCeti
