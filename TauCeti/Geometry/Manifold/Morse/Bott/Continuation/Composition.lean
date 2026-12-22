/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Continuation.Homotopy

/-!
# Composition of continuation maps of Bott complexes

Let `B`, `B'` and `B''` record the Bott complexes of Morse–Bott functions `f`, `f'` and `f''`, and
let `Q` and `Q'` be continuation pushforwards from `B` to `B'` and from `B'` to `B''`
(`TauCeti.BottChainData.Continuation`), coming from a homotopy from `f` to `f'` and one from `f'`
to `f''`. This file composes them and proves the composition law of continuation maps.

**The composite continuation.** A broken continuation trajectory from a component `C` of `f` to a
component `D''` of `f''` is a continuation trajectory of the first homotopy from `C` to a component
`D'` of `f'`, followed by one of the second homotopy from `D'` to `D''`. These form the fibre
products `𝓝(C, D') ×_D' 𝓝'(D', D'')`, of dimension `n_CD' + n'_D'D'' - dim D' = n_CD''`, and their
endpoint pushforwards are the composites `Q'_D'D'' Q_CD'` up to sign. The composite continuation
`TauCeti.BottChainData.Continuation.comp` has the pushforwards whose signed correspondences are
the composites of correspondences,

`(Q.comp Q')_CD'' = (-1)^ψ_CD'' ∑_D' Ψ'_D'D'' Ψ_CD'`.

They satisfy the face relation of continuation pushforwards: in the boundary of a fibre product,
the faces where the first trajectory breaks off at its end through a component `E'` of `f'` cancel
the faces where the second breaks off at its start through `E'`. The proof goes through the
component identity of the continuation chain map, which the composite of two chain maps satisfies,
and `TauCeti.BottChainData.Continuation.ofCorrespondence`, which turns that identity back into the
face relation.

So the continuation map of the composite is the composite of the continuation maps
(`TauCeti.BottChainData.Continuation.map_comp`,
`TauCeti.BottChainData.Continuation.chainMap_comp`). Composition is associative and has the
identity continuations `TauCeti.BottChainData.Continuation.refl` as units
(`TauCeti.BottChainData.Continuation.comp_assoc`,
`TauCeti.BottChainData.Continuation.refl_comp`, `TauCeti.BottChainData.Continuation.comp_refl`).

**The composition law.** Gluing the two homotopies along a neck of length `R` gives a homotopy
from `f` to `f''` with continuation pushforwards `Q''`. As `R → ∞` its continuation trajectories
break into the broken ones, so the parametrized continuation trajectories of the family of necks
are a homotopy of continuations, in the sense of `TauCeti.BottChainData.Continuation.Homotopy`,
from `Q.comp Q'` to `Q''`. Any such homotopy gives a chain homotopy from the composite of the
continuation chain maps of `Q` and `Q'` to the continuation chain map of `Q''`
(`TauCeti.BottChainData.Continuation.Homotopy.chainHomotopyComp`), so on the homology of the Bott
complexes the continuation map of `Q''` is the composite of those of `Q` and `Q'`
(`TauCeti.BottChainData.Continuation.Homotopy.homologyMap_chainMap_eq_comp`).

## Main definitions

* `TauCeti.BottChainData.Continuation.comp`: the composite continuation.
* `TauCeti.BottChainData.Continuation.Homotopy.chainHomotopyComp`: the chain homotopy from the
  composite of two continuation chain maps to the continuation chain map of a continuation
  homotopic to the composite.

## Main results

* `TauCeti.BottChainData.Continuation.correspondence_comp`: the correspondences of the composite
  are the composites of the correspondences.
* `TauCeti.BottChainData.Continuation.map_comp`, `TauCeti.BottChainData.Continuation.chainMap_comp`:
  the continuation map of the composite is the composite of the continuation maps.
* `TauCeti.BottChainData.Continuation.comp_assoc`, `TauCeti.BottChainData.Continuation.refl_comp`,
  `TauCeti.BottChainData.Continuation.comp_refl`: associativity and units.
* `TauCeti.BottChainData.Continuation.Homotopy.homologyMap_chainMap_eq_comp`: the composition law
  of continuation maps on homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2, Lemma 4.3 (the composition law for continuation maps of
  Morse complexes) and §6.2 (the Morse–Bott complex of geometric chains).
-/

public section

open CategoryTheory

namespace TauCeti

namespace BottChainData.Continuation

variable {ι ι' ι'' ι''' : Type*} {R : Type*} [Semiring R] [Fintype ι] [Fintype ι'] [Fintype ι'']
  [Fintype ι'''] {M : ι → Type*} {M' : ι' → Type*} {M'' : ι'' → Type*} {M''' : ι''' → Type*}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)]
  [∀ D, Module R (M' D)] [∀ D, AddCommGroup (M'' D)] [∀ D, Module R (M'' D)]
  [∀ D, AddCommGroup (M''' D)] [∀ D, Module R (M''' D)] {B : BottChainData R ι M}
  {B' : BottChainData R ι' M'} {B'' : BottChainData R ι'' M''} {B''' : BottChainData R ι''' M'''}
  (Q : Continuation B B') (Q' : Continuation B' B'')

/-- The composites `∑_D' Ψ'_D'D'' Ψ_CD'` of the correspondences of two continuations satisfy the
component identity of a continuation chain map. -/
private theorem boundary_comp_sum_correspondence_add (C : ι) (D : ι'') :
    (B''.rank D : ℤ).negOnePow •
        (B''.boundary D ∘ₗ ∑ E, Q'.correspondence E D ∘ₗ Q.correspondence C E) +
      ∑ E, B''.correspondence E D ∘ₗ ∑ E', Q'.correspondence E' E ∘ₗ Q.correspondence C E' =
    (B.rank C : ℤ).negOnePow •
        ((∑ E, Q'.correspondence E D ∘ₗ Q.correspondence C E) ∘ₗ B.boundary C) +
      ∑ E, (∑ E', Q'.correspondence E' D ∘ₗ Q.correspondence E E') ∘ₗ B.correspondence C E := by
  ext x : 1
  -- the component identities of `Q'` at `(E', D)` applied to `Ψ_CE' x`, and of `Q` at `(C, E')`
  -- followed by `Ψ'_E'D`, summed over the intermediate components `E'` of `B'`
  have h' := Finset.sum_congr (rfl : (Finset.univ : Finset ι') = Finset.univ) fun E' _ ↦
    Q'.boundary_comp_correspondence_add_apply E' D (Q.correspondence C E' x)
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset ι') = Finset.univ) fun E' _ ↦
    congrArg (Q'.correspondence E' D) (Q.boundary_comp_correspondence_add_apply C E' x)
  simp only [Finset.sum_add_distrib, map_add, map_sum, Units.smul_def, map_zsmul] at h h'
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum, Units.smul_def, Finset.smul_sum]
  -- the faces through the intermediate components cancel after exchanging the double sums
  rw [Finset.sum_comm (f := fun E' E ↦ Q'.correspondence E D (B'.correspondence E' E
    (Q.correspondence C E' x)))] at h'
  rw [Finset.sum_comm (f := fun E E' ↦ B''.correspondence E D (Q'.correspondence E' E
    (Q.correspondence C E' x))), Finset.sum_comm (f := fun E E' ↦ Q'.correspondence E' D
    (Q.correspondence E E' (B.correspondence C E x)))]
  exact h'.trans h

/-- **The composite continuation** of `Q` from `B` to `B'` and `Q'` from `B'` to `B''`: the
pushforwards along the broken continuation trajectories, oriented so that the signed
correspondence from `C` to `D` is the composite `∑_E Ψ'_ED Ψ_CE` of the correspondences
(`TauCeti.BottChainData.Continuation.correspondence_comp`). -/
def comp : Continuation B B'' :=
  ofCorrespondence (fun C D ↦ ∑ E, Q'.correspondence E D ∘ₗ Q.correspondence C E)
    (boundary_comp_sum_correspondence_add Q Q')

theorem comp_pushforward (C : ι) (D : ι'') :
    (Q.comp Q').pushforward C D = (bottContinuationExponent B.rank B''.rank B.dim C D).negOnePow •
      ∑ E, Q'.correspondence E D ∘ₗ Q.correspondence C E :=
  ofCorrespondence_pushforward _ _ C D

/-- The correspondences of the composite continuation are the composites of the
correspondences. -/
@[simp]
theorem correspondence_comp (C : ι) (D : ι'') :
    (Q.comp Q').correspondence C D = ∑ E, Q'.correspondence E D ∘ₗ Q.correspondence C E :=
  correspondence_ofCorrespondence _ _ C D

/-- **The continuation map of the composite** is the composite of the continuation maps. -/
@[simp]
theorem map_comp : (Q.comp Q').map = Q'.map ∘ₗ Q.map := by
  refine LinearMap.ext fun x ↦ funext fun D ↦ ?_
  simp only [map_apply, correspondence_comp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_comm

/-- **Composition of continuations is associative.** -/
theorem comp_assoc (Q'' : Continuation B'' B''') : (Q.comp Q').comp Q'' = Q.comp (Q'.comp Q'') :=
  ext_correspondence fun C D ↦ LinearMap.ext fun x ↦ by
    simp only [correspondence_comp, LinearMap.comp_apply, LinearMap.sum_apply,
      map_sum]
    exact Finset.sum_comm

/-- **The identity continuation is a left unit** for composition. -/
@[simp]
theorem refl_comp [DecidableEq ι] : (refl B).comp Q = Q :=
  ext_correspondence fun C D ↦ LinearMap.ext fun x ↦ by
    simp only [correspondence_comp, correspondence_refl, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.coe_proj, LinearMap.coe_single, Function.eval]
    rw [Finset.sum_eq_single C (fun E _ hE ↦ by rw [Pi.single_eq_of_ne hE, map_zero]) (by simp),
      Pi.single_eq_same]

/-- **The identity continuation is a right unit** for composition. -/
@[simp]
theorem comp_refl [DecidableEq ι'] : Q.comp (refl B') = Q :=
  ext_correspondence fun C D ↦ LinearMap.ext fun x ↦ by
    simp only [correspondence_comp, correspondence_refl, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.coe_proj, LinearMap.coe_single, Function.eval]
    rw [Finset.sum_eq_single D (fun E _ hE ↦ by rw [Pi.single_eq_of_ne' hE]) (by simp),
      Pi.single_eq_same]

end BottChainData.Continuation

/-! ### The composite continuation chain map -/

namespace BottChainData.Continuation

universe u v

variable {ι ι' ι'' : Type u} {R : Type*} [Ring R] [Fintype ι] [Fintype ι'] [Fintype ι'']
  {M : ι → Type v} {M' : ι' → Type v} {M'' : ι'' → Type v} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)] [∀ D, Module R (M' D)]
  [∀ D, AddCommGroup (M'' D)] [∀ D, Module R (M'' D)] {B : BottChainData R ι M}
  {B' : BottChainData R ι' M'} {B'' : BottChainData R ι'' M''} {Q : Continuation B B'}
  {Q' : Continuation B' B''} {S : ∀ C, ℤ → Submodule R (M C)} {S' : ∀ D, ℤ → Submodule R (M' D)}
  {S'' : ∀ D, ℤ → Submodule R (M'' D)}

/-- The pushforwards of the composite continuation shift the chain degree by `λ_C - λ''_D`, as
`TauCeti.BottChainData.Continuation.chainMap` requires, when those of its factors shift it by
`λ_C - λ'_E` and `λ'_E - λ''_D`. -/
theorem comp_pushforward_mem
    (hQ : ∀ C D j, ∀ x ∈ S C j, Q.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
    (hQ' : ∀ C D j, ∀ x ∈ S' C j, Q'.pushforward C D x ∈ S'' D (j + (B'.rank C - B''.rank D)))
    (C : ι) (D : ι'') (j : ℤ) (x : M C) (hx : x ∈ S C j) :
    (Q.comp Q').pushforward C D x ∈ S'' D (j + (B.rank C - B''.rank D)) := by
  rw [comp_pushforward, LinearMap.smul_apply, Units.smul_def]
  refine zsmul_mem ?_ _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, correspondence_apply,
    map_zsmul_unit]
  refine sum_mem fun E _ ↦ ?_
  rw [Units.smul_def, Units.smul_def]
  refine zsmul_mem (zsmul_mem ?_ _) _
  convert hQ' E D _ _ (hQ C E j x hx) using 2
  ring

variable (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1))
  (hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D))
  (hQ : ∀ C D j, ∀ x ∈ S C j, Q.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
  (hQ' : ∀ C D j, ∀ x ∈ S' C j, Q'.pushforward C D x ∈ S'' D (j + (B'.rank C - B''.rank D)))

/-- **The continuation chain map of the composite** is the composite of the continuation chain
maps. -/
theorem chainMap_comp :
    (Q.comp Q').chainMap hboundary hpushforward hboundary'' hpushforward''
        (comp_pushforward_mem hQ hQ') =
      Q.chainMap hboundary hpushforward hboundary' hpushforward' hQ ≫
        Q'.chainMap hboundary' hpushforward' hboundary'' hpushforward'' hQ' := by
  ext k x : 3
  refine Subtype.ext ((chainMap_f_apply _ _ _ _ _ _ k x).trans ?_)
  simp only [map_comp, LinearMap.comp_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp]
  -- The objects of the Bott chain complexes are the total-degree pieces only after unfolding
  -- `chainComplex`, so `chainMap_f_apply` does not rewrite the goal; it is applied as a term to
  -- each factor.
  exact ((congrArg Q'.map (Q.chainMap_f_apply hboundary hpushforward hboundary' hpushforward' hQ k
    x)).symm.trans (Q'.chainMap_f_apply hboundary' hpushforward' hboundary'' hpushforward'' hQ' k
      _).symm)

end BottChainData.Continuation

/-! ### The composition law -/

namespace BottChainData.Continuation.Homotopy

universe u v

variable {ι ι' ι'' : Type u} {R : Type*} [Ring R] [Fintype ι] [Fintype ι'] [Fintype ι'']
  {M : ι → Type v} {M' : ι' → Type v} {M'' : ι'' → Type v} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)] [∀ D, Module R (M' D)]
  [∀ D, AddCommGroup (M'' D)] [∀ D, Module R (M'' D)] {B : BottChainData R ι M}
  {B' : BottChainData R ι' M'} {B'' : BottChainData R ι'' M''} {Q : Continuation B B'}
  {Q' : Continuation B' B''} {Q'' : Continuation B B''} (K : Homotopy (Q.comp Q') Q'')
  {S : ∀ C, ℤ → Submodule R (M C)} {S' : ∀ D, ℤ → Submodule R (M' D)}
  {S'' : ∀ D, ℤ → Submodule R (M'' D)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (hboundary'' : ∀ C j, ∀ x ∈ S'' C j, B''.boundary C x ∈ S'' C (j - 1))
  (hpushforward'' : ∀ C D j, ∀ x ∈ S'' C j,
    B''.pushforward C D x ∈ S'' D (j + bottDegreeShift B''.rank C D))
  (hQ : ∀ C D j, ∀ x ∈ S C j, Q.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
  (hQ' : ∀ C D j, ∀ x ∈ S' C j, Q'.pushforward C D x ∈ S'' D (j + (B'.rank C - B''.rank D)))
  (hQ'' : ∀ C D j, ∀ x ∈ S C j, Q''.pushforward C D x ∈ S'' D (j + (B.rank C - B''.rank D)))
  (hK : ∀ C D j, ∀ x ∈ S C j, K.pushforward C D x ∈ S'' D (j + (B.rank C - B''.rank D) + 1))

/-- **The chain homotopy of the composition law**: a homotopy `K` from the composite continuation
`Q.comp Q'` to a continuation `Q''`, with pushforwards of the right degrees, gives a chain homotopy
from the composite of the continuation chain maps of `Q` and `Q'` to the continuation chain map
of `Q''`. -/
noncomputable def chainHomotopyComp :
    _root_.Homotopy
      (Q.chainMap hboundary hpushforward hboundary' hpushforward' hQ ≫
        Q'.chainMap hboundary' hpushforward' hboundary'' hpushforward'' hQ')
      (Q''.chainMap hboundary hpushforward hboundary'' hpushforward'' hQ'') :=
  (_root_.Homotopy.ofEq (chainMap_comp hboundary hpushforward hboundary' hpushforward' hboundary''
      hpushforward'' hQ hQ').symm).trans
    (K.chainHomotopy hboundary hpushforward hboundary'' hpushforward''
      (comp_pushforward_mem hQ hQ') hQ'' hK)

include hK in
/-- **The composition law of continuation maps**: if a continuation `Q''` is homotopic to the
composite `Q.comp Q'`, by a homotopy with pushforwards of the right degree, its continuation chain
map induces on the homology of the Bott chain complexes the composite of the maps induced by `Q`
and `Q'`. -/
theorem homologyMap_chainMap_eq_comp (k : ℤ) :
    HomologicalComplex.homologyMap
        (Q''.chainMap hboundary hpushforward hboundary'' hpushforward'' hQ'') k =
      HomologicalComplex.homologyMap
          (Q.chainMap hboundary hpushforward hboundary' hpushforward' hQ) k ≫
        HomologicalComplex.homologyMap
          (Q'.chainMap hboundary' hpushforward' hboundary'' hpushforward'' hQ') k :=
  ((K.chainHomotopyComp hboundary hpushforward hboundary' hpushforward' hboundary''
    hpushforward'' hQ hQ' hQ'' hK).homologyMap_eq k).symm.trans
      (HomologicalComplex.homologyMap_comp _ _ k)

end BottChainData.Continuation.Homotopy

end TauCeti
