/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Orbit
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Coloring

/-!
# Bipartite reflections and the coroot flip

The identification `b.almostPosFlipEquiv` of the almost-positive roots of a base `b` with those of
its coroot flip `b.flip` intertwines the bipartite reflections `τ_x` for a two-colouring `c` of the
Dynkin diagram of `b` with those for the transported colouring `b.coloringFlip c`.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] [DecidableEq ι] (b : P.Base)

omit [DecidableEq ι] in
/-- The colour-class product of the transported colouring acts on root indices as the colour-class
product of `c`. -/
private lemma weylGroupToPerm_colorClassProd_coloringFlip
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    P.flip.weylGroupToPerm ((weylCoxeterSystem P.flip b.flip).colorClassProd (b.coloringFlip c) x) =
      P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) := by
  classical
  have hset : (Finset.univ.filter fun i : b.flip.support ↦ b.coloringFlip c i = x).map
      b.flipSupportEquiv.toEmbedding = Finset.univ.filter fun i : b.support ↦ c i = x := by
    ext i
    simp [Finset.mem_map_equiv, coloringFlip_apply]
  rw [CoxeterSystem.colorClassProd_def, CoxeterSystem.colorClassProd_def,
    Finset.map_noncommProd, Finset.map_noncommProd]
  simp only [weylCoxeterSystem_simple]
  rw [Finset.noncommProd_congr (β := Equiv.Perm ι) hset.symm (fun _ _ ↦ rfl)]
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  ext j
  simp only [Function.comp_apply, weylGroupToPerm_ofIdx_apply, P.flip_reflectionPerm,
    Equiv.coe_toEmbedding, coe_flipSupportEquiv_apply]

/-- The identification `b.almostPosFlipEquiv` intertwines the bipartite reflections `τ_x` of `b`
for `c` with those of `b.flip` for the transported colouring `b.coloringFlip c`. -/
theorem bipartiteAlmostPosReflection_almostPosFlipEquiv
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (γ : b.almostPosRoots) :
    b.flip.bipartiteAlmostPosReflection (b.coloringFlip c) x (b.almostPosFlipEquiv γ) =
      b.almostPosFlipEquiv (b.bipartiteAlmostPosReflection c x γ) := by
  apply Subtype.ext
  rcases b.mem_almostPosRoots.mp γ.property with hpos | ⟨k, hk⟩
  · have hpos' : b.flip.IsPos (b.almostPosFlipEquiv γ : ι) := by
      rwa [b.coe_almostPosFlipEquiv, b.isPos_flip_iff]
    rw [b.flip.coe_bipartiteAlmostPosReflection_of_isPos _ x _ hpos',
      b.coe_almostPosFlipEquiv, b.coe_almostPosFlipEquiv,
      b.coe_bipartiteAlmostPosReflection_of_isPos c x γ hpos,
      b.weylGroupToPerm_colorClassProd_coloringFlip c x]
  · have hγ : γ = b.almostPosNegativeSimple k :=
      Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
    subst hγ
    have hk' : b.coloringFlip c (b.flipSupportEquiv.symm k) = c k := by
      rw [coloringFlip_apply, Equiv.apply_symm_apply]
    rw [almostPosFlipEquiv_almostPosNegativeSimple]
    by_cases hck : c k = x
    · rw [b.flip.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq _ (hk'.trans hck),
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c hck,
        b.coe_almostPosFlipEquiv, b.flip.coe_almostPosSimple, b.coe_almostPosSimple,
        ← b.coe_flipSupportEquiv_apply, Equiv.apply_symm_apply]
    · rw [b.flip.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne _ (hk'.trans_ne hck),
        b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hck,
        almostPosFlipEquiv_almostPosNegativeSimple]

end RootPairing.Base
