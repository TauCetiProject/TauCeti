/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.HomotopyEquiv
public import TauCeti.Algebra.Homology.Hypercube.Grading
public import TauCeti.Algebra.Homology.Hypercube.Transfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy equivalences of hypercubes of chain complexes

A homotopy equivalence between two hypercubes of chain complexes `H` and `H'` of the same dimension
consists of maps of hypercubes `F : H → H'` and `G : H' → H` and homotopies of hypercube maps from
`G ∘ F` to the identity of `H` and from `F ∘ G` to the identity of `H'`
(`TauCeti.ChainHypercube.HomotopyEquiv`). Its total maps form a homotopy equivalence of the total
complexes (`TauCeti.ChainHypercube.HomotopyEquiv.total`), and its components at a vertex `S` form a
homotopy equivalence of the vertex complexes (`TauCeti.ChainHypercube.HomotopyEquiv.vertex`).

The main result is the converse at the vertices: **a map of hypercubes whose vertex maps are
homotopy equivalences is a homotopy equivalence of hypercubes**
(`TauCeti.ChainHypercube.HomotopyEquiv.ofVertex`). The higher components of the inverse and of the
two homotopies, along the diagonals of the cube, are constructed from the given map of hypercubes,
the hypercube differentials and the vertex homotopy equivalences, without any additional higher
homotopy data. This is the comparison principle for surgery hypercubes: replacing the vertex
complexes of a hypercube by homotopy equivalent ones, through a map of hypercubes, does not change
it up to homotopy equivalence, and in particular does not change the homotopy type of its total
complex.

The proof goes through the mapping cone. The cone of a map of hypercubes `F` is a hypercube on the
vertex modules `C S × C' S` (`TauCeti.ChainHypercube.Hom.cone`), with the arrows
`(x, y) ↦ (-D_{S,T} x, F_{S,T} x + D'_{S,T} y)`; its vertex complexes are the mapping cones of the
vertex maps `F_{S,S}` and its total complex is the mapping cone of the total map of `F`
(`TauCeti.ChainHypercube.Hom.total_cone_apply`). When `F_{S,S}` is a homotopy equivalence its
mapping cone contracts onto zero (`TauCeti.LinearHomotopyEquiv.coneContraction`), and transferring
the cone along these vertex contractions (`TauCeti.ChainHypercube.transferHomotopy`) gives a
contracting homotopy `K` of the cone which is itself a homotopy of hypercube maps, with components
`K_{S,T}` only for `S ⊆ T`. Writing `K_{S,T}` in blocks, its component from `C' S` to `C T` is the
inverse `G_{S,T}`, its component from `C S` to `C T` is the homotopy from `G ∘ F` to the identity,
and the negative of its component from `C' S` to `C' T` is the homotopy from `F ∘ G` to the
identity.

**Gradings.** For gradings `Cg` and `Cg'` of the vertex modules with step `e`
(`TauCeti.Algebra.Homology.Hypercube.Grading`), a homotopy equivalence of hypercubes is graded
(`TauCeti.ChainHypercube.HomotopyEquiv.IsGraded`) when its maps and homotopies are graded, that is,
when its total maps have degree zero and its total homotopies degree `e`
(`TauCeti.ChainHypercube.HomotopyEquiv.isGraded_iff_isGraded_total`). The comparison principle
respects gradings: if `H`, `H'` and `F` are graded and the vertex maps `F_{S,S}` are the forward
maps of graded homotopy equivalences, whose inverses have degree zero and whose homotopies have
degree `e`, then the homotopy equivalence `TauCeti.ChainHypercube.HomotopyEquiv.ofVertex` is graded
(`TauCeti.ChainHypercube.HomotopyEquiv.isGraded_ofVertex`). This is what a comparison of graded
surgery hypercubes up to homotopy equivalence needs: the total complexes are then homotopy
equivalent as graded complexes, not only as ungraded ones. The proof grades the mapping cone, with
the source shifted by `-e` (`TauCeti.ChainHypercube.Hom.isGraded_cone_iff`), and the contractions
of the vertex cones
(`TauCeti.LinearHomotopyEquiv.IsGraded.isHomogeneous_coneContraction_homotopy`), and then uses that
the transfer along graded contractions gives a graded homotopy
(`TauCeti.ChainHypercube.IsGraded.transferHomotopy`).

## Main definitions

* `TauCeti.ChainHypercube.Hom.cone`: the mapping cone of a map of hypercubes.
* `TauCeti.ChainHypercube.HomotopyEquiv H H'`: the homotopy equivalences of hypercubes.
* `TauCeti.ChainHypercube.HomotopyEquiv.total`, `TauCeti.ChainHypercube.HomotopyEquiv.vertex`: the
  homotopy equivalences of the total complexes and of the vertex complexes.
* `TauCeti.ChainHypercube.HomotopyEquiv.ofVertex`: the homotopy equivalence of hypercubes extending
  a map of hypercubes whose vertex maps are homotopy equivalences.
* `TauCeti.ChainHypercube.HomotopyEquiv.IsGraded`: graded homotopy equivalences of hypercubes.

## Main results

* `TauCeti.ChainHypercube.HomotopyEquiv.exists_hom_eq_iff`: a map of hypercubes is the forward map
  of a homotopy equivalence of hypercubes exactly when each of its vertex maps is the forward map
  of a homotopy equivalence of the vertex complexes.
* `TauCeti.ChainHypercube.HomotopyEquiv.exists_hom_eq_of_linearEquiv`: this holds in particular when
  the vertex maps are linear equivalences.
* `TauCeti.ChainHypercube.Hom.isGraded_cone_iff`: the mapping cone of a map of hypercubes is graded
  exactly when the hypercubes and the map are.
* `TauCeti.ChainHypercube.HomotopyEquiv.isGraded_ofVertex` and
  `TauCeti.ChainHypercube.HomotopyEquiv.exists_isGraded_hom_eq_iff`: the graded forms of the
  comparison principle.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes, maps and homotopies between them).
* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, 1994, §1.5 (mapping cones and homotopy equivalences).
-/

public section

open Finset

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι]
  {C C' : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'}

namespace Hom

/-! ### The mapping cone of a map of hypercubes -/

/-- The **mapping cone** of a map `F` of hypercubes from `H` to `H'`: the hypercube on the vertex
modules `C S × C' S` with the arrows `(x, y) ↦ (-D_{S,T} x, F_{S,T} x + D'_{S,T} y)`. Its vertex
complexes are the mapping cones of the vertex maps `F_{S,S}`
(`TauCeti.ChainHypercube.Hom.arrow_cone_self`). -/
def cone (F : Hom H H') : ChainHypercube R (fun S ↦ C S × C' S) where
  arrow S T := (-(H.arrow S T ∘ₗ LinearMap.fst R (C S) (C' S))).prod
    (F.arrow S T ∘ₗ LinearMap.fst R (C S) (C' S) + H'.arrow S T ∘ₗ LinearMap.snd R (C S) (C' S))
  arrow_eq_zero S T h := by
    refine LinearMap.ext fun x ↦ ?_
    simp [H.arrow_eq_zero h, H'.arrow_eq_zero h, F.arrow_eq_zero h]
  sum_arrow_comp_arrow_of_subset S T _ := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
    · have h := LinearMap.congr_fun (H.sum_arrow_comp_arrow S T) x
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      simp [Prod.fst_sum, h]
    · have h₁ := LinearMap.congr_fun (H'.sum_arrow_comp_arrow S T) y
      have h₂ := LinearMap.congr_fun (F.sum_comp_arrow_eq_sum_arrow_comp S T) x
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h₁ h₂
      simp [Finset.sum_add_distrib, Prod.snd_sum, h₁, h₂]

variable (F : Hom H H')

@[simp]
theorem arrow_cone_apply (S T : Finset ι) (x : C S × C' S) :
    F.cone.arrow S T x = (-H.arrow S T x.1, F.arrow S T x.1 + H'.arrow S T x.2) :=
  (rfl)

/-- The vertex complexes of the mapping cone are the mapping cones of the vertex maps. -/
theorem arrow_cone_self (S : Finset ι) :
    F.cone.arrow S S = LinearMap.mappingCone (H.arrow S S) (H'.arrow S S) (F.arrow S S) :=
  LinearMap.ext fun _ ↦ by simp

/-- **The total complex of the mapping cone is the mapping cone of the total map**: under
`Π S, C S × C' S ≃ (Π S, C S) × (Π S, C' S)`, the total differential of the cone is
`(x, y) ↦ (-D x, F x + D' y)`. -/
theorem total_cone_apply (x : (S : Finset ι) → C S × C' S) (T : Finset ι) :
    F.cone.total x T = (-H.total (fun S ↦ (x S).1) T,
      F.total (fun S ↦ (x S).1) T + H'.total (fun S ↦ (x S).2) T) := by
  refine Prod.ext ?_ ?_ <;> simp [Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]

/-- The identity of the mapping cone is the product of the identities of `H` and `H'`. -/
@[simp]
theorem arrow_id_cone_apply [DecidableEq ι] (S T : Finset ι) (x : C S × C' S) :
    (Hom.id F.cone).arrow S T x = ((Hom.id H).arrow S T x.1, (Hom.id H').arrow S T x.2) := by
  by_cases h : S = T
  · subst h
    simp
  · simp only [Hom.arrow_id_of_ne h, LinearMap.zero_apply, Prod.mk_zero_zero]

end Hom

/-! ### Homotopy equivalences of hypercubes -/

variable [DecidableEq ι]

variable (H H') in
/-- A **homotopy equivalence of hypercubes** from `H` to `H'`: maps of hypercubes `hom : H → H'`
and `inv : H' → H` with homotopies of hypercube maps from `inv ∘ hom` to the identity of `H` and
from `hom ∘ inv` to the identity of `H'`. -/
structure HomotopyEquiv where
  /-- The forward map. -/
  hom : Hom H H'
  /-- The homotopy inverse. -/
  inv : Hom H' H
  /-- The homotopy from `inv ∘ hom` to the identity of `H`. -/
  homotopyHomInvId : Hom.Homotopy (inv.comp hom) (Hom.id H)
  /-- The homotopy from `hom ∘ inv` to the identity of `H'`. -/
  homotopyInvHomId : Hom.Homotopy (hom.comp inv) (Hom.id H')

namespace HomotopyEquiv

/-- Two homotopy equivalences of hypercubes are equal when their maps and the components of their
homotopies agree. -/
@[ext]
theorem ext {e e' : HomotopyEquiv H H'} (hom : e.hom = e'.hom) (inv : e.inv = e'.inv)
    (homotopyHomInvId :
      ∀ S T, e.homotopyHomInvId.arrow S T = e'.homotopyHomInvId.arrow S T)
    (homotopyInvHomId :
      ∀ S T, e.homotopyInvHomId.arrow S T = e'.homotopyInvHomId.arrow S T) : e = e' := by
  obtain ⟨F, G, K, L⟩ := e
  obtain ⟨F', G', K', L'⟩ := e'
  obtain rfl : F = F' := hom
  obtain rfl : G = G' := inv
  obtain rfl : K = K' := Hom.Homotopy.ext (funext₂ homotopyHomInvId)
  obtain rfl : L = L' := Hom.Homotopy.ext (funext₂ homotopyInvHomId)
  rfl

variable (H) in
/-- The identity homotopy equivalence of a hypercube, with zero homotopies. -/
def refl : HomotopyEquiv H H where
  hom := Hom.id H
  inv := Hom.id H
  homotopyHomInvId := Hom.Homotopy.ofTotal 0 (fun _ _ _ ↦ by simp) (by simp)
  homotopyInvHomId := Hom.Homotopy.ofTotal 0 (fun _ _ _ ↦ by simp) (by simp)

@[simp] theorem refl_hom : (refl H).hom = Hom.id H := (rfl)

@[simp] theorem refl_inv : (refl H).inv = Hom.id H := (rfl)

/-- The homotopy `homotopyHomInvId` of the identity equivalence vanishes. -/
@[simp]
theorem arrow_refl_homotopyHomInvId (S T : Finset ι) :
    (refl H).homotopyHomInvId.arrow S T = 0 := by
  simp [refl]

/-- The homotopy `homotopyInvHomId` of the identity equivalence vanishes. -/
@[simp]
theorem arrow_refl_homotopyInvHomId (S T : Finset ι) :
    (refl H).homotopyInvHomId.arrow S T = 0 := by
  simp [refl]

/-- The inverse homotopy equivalence, exchanging the maps and the homotopies. -/
def symm (e : HomotopyEquiv H H') : HomotopyEquiv H' H where
  hom := e.inv
  inv := e.hom
  homotopyHomInvId := e.homotopyInvHomId
  homotopyInvHomId := e.homotopyHomInvId

@[simp] theorem symm_hom (e : HomotopyEquiv H H') : e.symm.hom = e.inv := (rfl)

@[simp] theorem symm_inv (e : HomotopyEquiv H H') : e.symm.inv = e.hom := (rfl)

/-- The inverse equivalence exchanges the two homotopies. -/
@[simp]
theorem arrow_symm_homotopyHomInvId (e : HomotopyEquiv H H') (S T : Finset ι) :
    e.symm.homotopyHomInvId.arrow S T = e.homotopyInvHomId.arrow S T :=
  (rfl)

/-- The inverse equivalence exchanges the two homotopies. -/
@[simp]
theorem arrow_symm_homotopyInvHomId (e : HomotopyEquiv H H') (S T : Finset ι) :
    e.symm.homotopyInvHomId.arrow S T = e.homotopyHomInvId.arrow S T :=
  (rfl)

@[simp] theorem symm_symm (e : HomotopyEquiv H H') : e.symm.symm = e := (rfl)

/-- **The total maps of a homotopy equivalence of hypercubes form a homotopy equivalence of the
total complexes**, with the total homotopies. -/
def total (e : HomotopyEquiv H H') : LinearHomotopyEquiv H.total H'.total where
  hom := e.hom.total
  inv := e.inv.total
  homotopyHomInvId := e.homotopyHomInvId.total
  homotopyInvHomId := e.homotopyInvHomId.total
  hom_comm := e.hom.total_comm.symm
  inv_comm := e.inv.total_comm.symm
  homotopyHomInvId_comm := by
    rw [← Hom.total_comp, ← Hom.total_id (H := H)]
    exact e.homotopyHomInvId.total_sub_total
  homotopyInvHomId_comm := by
    rw [← Hom.total_comp, ← Hom.total_id (H := H')]
    exact e.homotopyInvHomId.total_sub_total

@[simp] theorem total_hom (e : HomotopyEquiv H H') : e.total.hom = e.hom.total := (rfl)

@[simp] theorem total_inv (e : HomotopyEquiv H H') : e.total.inv = e.inv.total := (rfl)

/-- The homotopy `homotopyHomInvId` of the total equivalence is the total homotopy. -/
@[simp]
theorem total_homotopyHomInvId (e : HomotopyEquiv H H') :
    e.total.homotopyHomInvId = e.homotopyHomInvId.total :=
  (rfl)

/-- The homotopy `homotopyInvHomId` of the total equivalence is the total homotopy. -/
@[simp]
theorem total_homotopyInvHomId (e : HomotopyEquiv H H') :
    e.total.homotopyInvHomId = e.homotopyInvHomId.total :=
  (rfl)

/-- **The vertex components of a homotopy equivalence of hypercubes form a homotopy equivalence of
the vertex complexes**: at a vertex `S`, the components `hom_{S,S}` and `inv_{S,S}`, with the
components of the homotopies at `S`. -/
def vertex (e : HomotopyEquiv H H') (S : Finset ι) :
    LinearHomotopyEquiv (H.arrow S S) (H'.arrow S S) where
  hom := e.hom.arrow S S
  inv := e.inv.arrow S S
  homotopyHomInvId := e.homotopyHomInvId.arrow S S
  homotopyInvHomId := e.homotopyInvHomId.arrow S S
  hom_comm := (e.hom.arrow_comp_arrow_self S).symm
  inv_comm := (e.inv.arrow_comp_arrow_self S).symm
  homotopyHomInvId_comm := by
    have h := e.homotopyHomInvId.arrow_sub_arrow_self S
    rwa [Hom.arrow_comp, sum_comp_self e.hom.arrow_eq_zero e.inv.arrow_eq_zero,
      Hom.arrow_id_self] at h
  homotopyInvHomId_comm := by
    have h := e.homotopyInvHomId.arrow_sub_arrow_self S
    rwa [Hom.arrow_comp, sum_comp_self e.inv.arrow_eq_zero e.hom.arrow_eq_zero,
      Hom.arrow_id_self] at h

@[simp] theorem vertex_hom (e : HomotopyEquiv H H') (S : Finset ι) :
    (e.vertex S).hom = e.hom.arrow S S := (rfl)

@[simp] theorem vertex_inv (e : HomotopyEquiv H H') (S : Finset ι) :
    (e.vertex S).inv = e.inv.arrow S S := (rfl)

/-- The homotopy `homotopyHomInvId` of the vertex equivalence is the component at the vertex. -/
@[simp]
theorem vertex_homotopyHomInvId (e : HomotopyEquiv H H') (S : Finset ι) :
    (e.vertex S).homotopyHomInvId = e.homotopyHomInvId.arrow S S :=
  (rfl)

/-- The homotopy `homotopyInvHomId` of the vertex equivalence is the component at the vertex. -/
@[simp]
theorem vertex_homotopyInvHomId (e : HomotopyEquiv H H') (S : Finset ι) :
    (e.vertex S).homotopyInvHomId = e.homotopyInvHomId.arrow S S :=
  (rfl)

/-- The total equivalence of the identity is the identity. -/
@[simp]
theorem total_refl : (refl H).total = LinearHomotopyEquiv.refl H.total := by
  refine LinearHomotopyEquiv.ext ?_ ?_ ?_ ?_ <;> simp [refl]

/-- The total equivalence of the inverse is the inverse of the total equivalence. -/
@[simp]
theorem total_symm (e : HomotopyEquiv H H') : e.symm.total = e.total.symm :=
  LinearHomotopyEquiv.ext (by simp) (by simp) (by simp [symm]) (by simp [symm])

/-- The vertex equivalence of the identity is the identity. -/
@[simp]
theorem vertex_refl (S : Finset ι) :
    (refl H).vertex S = LinearHomotopyEquiv.refl (H.arrow S S) :=
  LinearHomotopyEquiv.ext (by simp) (by simp) (by simp) (by simp)

/-- The vertex equivalence of the inverse is the inverse of the vertex equivalence. -/
@[simp]
theorem vertex_symm (e : HomotopyEquiv H H') (S : Finset ι) :
    e.symm.vertex S = (e.vertex S).symm :=
  LinearHomotopyEquiv.ext (by simp) (by simp) (by simp) (by simp)

/-! ### Vertexwise homotopy equivalences -/

section OfVertex

variable (F : Hom H H') (e : ∀ S, LinearHomotopyEquiv (H.arrow S S) (H'.arrow S S))
  (he : ∀ S, (e S).hom = F.arrow S S)

/-- The contractions of the vertex complexes of the mapping cone onto zero. -/
private noncomputable def coneVertexContraction (S : Finset ι) :
    LinearSpecialContraction (F.cone.arrow S S) (0 : Module.End R PUnit.{1}) :=
  ((e S).coneContraction (H.arrow_comp_arrow_self S) (H'.arrow_comp_arrow_self S)).copy _ _ _
    (by rw [he, Hom.arrow_cone_self]) rfl rfl rfl rfl

/-- The contracting homotopy of the mapping cone, a homotopy of hypercube maps. -/
private noncomputable def coneHomotopy :
    Hom.Homotopy (Hom.id F.cone)
      ((F.cone.transferIncl (coneVertexContraction F e he)).comp
        (F.cone.transferProj (coneVertexContraction F e he))) :=
  F.cone.transferHomotopy (coneVertexContraction F e he)

/-- The contracting equation of the cone, `1 = D K + K D`, componentwise. -/
private theorem coneHomotopy_eq (S T : Finset ι) (x : C S × C' S) :
    (Hom.id F.cone).arrow S T x = ∑ U, F.cone.arrow U T ((coneHomotopy F e he).arrow S U x) +
      ∑ U, (coneHomotopy F e he).arrow U T (F.cone.arrow S U x) := by
  have h := LinearMap.congr_fun ((coneHomotopy F e he).arrow_sub_arrow S T) x
  have h₀ : ((F.cone.transferIncl (coneVertexContraction F e he)).comp
      (F.cone.transferProj (coneVertexContraction F e he))).arrow S T = 0 := by
    rw [Hom.arrow_comp]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [Subsingleton.elim ((F.cone.transferProj (coneVertexContraction F e he)).arrow S U) 0,
      LinearMap.comp_zero]
  rw [h₀, sub_zero] at h
  simpa using h

/-- The homotopy inverse: the block of the contracting homotopy of the cone from `C' S` to `C T`. -/
private noncomputable def coneInv : Hom H' H where
  arrow S T := LinearMap.fst R (C T) (C' T) ∘ₗ (coneHomotopy F e he).arrow S T ∘ₗ
    LinearMap.inr R (C S) (C' S)
  arrow_eq_zero S T h := by rw [(coneHomotopy F e he).arrow_eq_zero h]; simp
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T _ := by
    refine LinearMap.ext fun y ↦ ?_
    have h := congrArg Prod.fst (coneHomotopy_eq F e he S T (0, y))
    simp only [Hom.arrow_id_cone_apply, Prod.fst_add, Prod.fst_sum, Hom.arrow_cone_apply,
      map_zero, zero_add, neg_zero, Finset.sum_neg_distrib] at h
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.inr_apply,
      LinearMap.fst_apply]
    linear_combination (norm := abel) h

/-- The homotopy from `G ∘ F` to the identity of `H`: the block of the contracting homotopy of the
cone from `C S` to `C T`. -/
private noncomputable def coneHomotopyHomInvId :
    Hom.Homotopy ((coneInv F e he).comp F) (Hom.id H) where
  arrow S T := LinearMap.fst R (C T) (C' T) ∘ₗ (coneHomotopy F e he).arrow S T ∘ₗ
    LinearMap.inl R (C S) (C' S)
  arrow_eq_zero S T h := by rw [(coneHomotopy F e he).arrow_eq_zero h]; simp
  arrow_sub_arrow_of_subset S T _ := by
    refine LinearMap.ext fun x ↦ ?_
    have h := congrArg Prod.fst (coneHomotopy_eq F e he S T (x, 0))
    have hs : ∀ U, (coneHomotopy F e he).arrow U T (-H.arrow S U x, F.arrow S U x) =
        (coneHomotopy F e he).arrow U T (0, F.arrow S U x) -
          (coneHomotopy F e he).arrow U T (H.arrow S U x, 0) := fun U ↦ by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    simp only [Hom.arrow_id_cone_apply, Prod.fst_add, Prod.fst_sum, Hom.arrow_cone_apply,
      map_zero, add_zero, Finset.sum_neg_distrib, hs, Prod.fst_sub, Finset.sum_sub_distrib] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Hom.arrow_comp, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply,
      coneInv]
    linear_combination (norm := abel) -h

/-- The homotopy from `F ∘ G` to the identity of `H'`: the negative of the block of the
contracting homotopy of the cone from `C' S` to `C' T`. -/
private noncomputable def coneHomotopyInvHomId :
    Hom.Homotopy (F.comp (coneInv F e he)) (Hom.id H') where
  arrow S T := -(LinearMap.snd R (C T) (C' T) ∘ₗ (coneHomotopy F e he).arrow S T ∘ₗ
    LinearMap.inr R (C S) (C' S))
  arrow_eq_zero S T h := by rw [(coneHomotopy F e he).arrow_eq_zero h]; simp
  arrow_sub_arrow_of_subset S T _ := by
    refine LinearMap.ext fun y ↦ ?_
    have h := congrArg Prod.snd (coneHomotopy_eq F e he S T (0, y))
    simp only [Hom.arrow_id_cone_apply, Prod.snd_add, Prod.snd_sum, Hom.arrow_cone_apply,
      map_zero, zero_add, neg_zero, Finset.sum_add_distrib] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Hom.arrow_comp, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.inr_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, coneInv, Finset.sum_neg_distrib, LinearMap.comp_neg,
      LinearMap.neg_comp]
    linear_combination (norm := abel) -h

/-- **A map of hypercubes whose vertex maps are homotopy equivalences is a homotopy equivalence of
hypercubes.** Given homotopy equivalences `e S` of the vertex complexes with forward maps the
vertex maps `F_{S,S}`, this is a homotopy equivalence of hypercubes with forward map `F`. Its
inverse and homotopies are the blocks of a contracting homotopy of the mapping cone of `F`, obtained
by transferring the cone along the contractions of the mapping cones of the `e S`
(`TauCeti.LinearHomotopyEquiv.coneContraction`). Only the forward map is the given data: in
general no component of the inverse or of the homotopies equals the corresponding map of `e S`,
not even at a single vertex, since the contractions of the vertex cones are normalized. The
equivalences `e S` are only used through these contractions. -/
noncomputable def ofVertex : HomotopyEquiv H H' where
  hom := F
  inv := coneInv F e he
  homotopyHomInvId := coneHomotopyHomInvId F e he
  homotopyInvHomId := coneHomotopyInvHomId F e he

@[simp] theorem ofVertex_hom : (ofVertex F e he).hom = F := (rfl)

/-- The components of the inverse of `ofVertex` are the blocks of the contracting homotopy of the
cone from `C' S` to `C T`. -/
private theorem arrow_ofVertex_inv (S T : Finset ι) :
    (ofVertex F e he).inv.arrow S T = LinearMap.fst R (C T) (C' T) ∘ₗ
      (coneHomotopy F e he).arrow S T ∘ₗ LinearMap.inr R (C S) (C' S) :=
  (rfl)

/-- The components of the homotopy from `G ∘ F` to the identity in `ofVertex` are the blocks of the
contracting homotopy of the cone from `C S` to `C T`. -/
private theorem arrow_ofVertex_homotopyHomInvId (S T : Finset ι) :
    (ofVertex F e he).homotopyHomInvId.arrow S T = LinearMap.fst R (C T) (C' T) ∘ₗ
      (coneHomotopy F e he).arrow S T ∘ₗ LinearMap.inl R (C S) (C' S) :=
  (rfl)

/-- The components of the homotopy from `F ∘ G` to the identity in `ofVertex` are the negatives of
the blocks of the contracting homotopy of the cone from `C' S` to `C' T`. -/
private theorem arrow_ofVertex_homotopyInvHomId (S T : Finset ι) :
    (ofVertex F e he).homotopyInvHomId.arrow S T = -(LinearMap.snd R (C T) (C' T) ∘ₗ
      (coneHomotopy F e he).arrow S T ∘ₗ LinearMap.inr R (C S) (C' S)) :=
  (rfl)

end OfVertex

/-- **A map of hypercubes is the forward map of a homotopy equivalence of hypercubes exactly when
each of its vertex maps is the forward map of a homotopy equivalence of the vertex complexes.** -/
theorem exists_hom_eq_iff (F : Hom H H') :
    (∃ e : HomotopyEquiv H H', e.hom = F) ↔
      ∀ S, ∃ e : LinearHomotopyEquiv (H.arrow S S) (H'.arrow S S), e.hom = F.arrow S S := by
  refine ⟨fun ⟨e, he⟩ S ↦ ⟨e.vertex S, by rw [vertex_hom, he]⟩, fun h ↦ ?_⟩
  choose e he using h
  exact ⟨ofVertex F e he, ofVertex_hom F e he⟩

/-- **A map of hypercubes whose vertex maps are linear equivalences is the forward map of a homotopy
equivalence of hypercubes.** -/
theorem exists_hom_eq_of_linearEquiv (F : Hom H H') (e : ∀ S, C S ≃ₗ[R] C' S)
    (he : ∀ S, F.arrow S S = (e S).toLinearMap) : ∃ E : HomotopyEquiv H H', E.hom = F :=
  (exists_hom_eq_iff F).2 fun S ↦
    ⟨.ofLinearEquiv (e S) (by rw [← he, F.arrow_comp_arrow_self]),
      (LinearHomotopyEquiv.ofLinearEquiv_hom _ _).trans (he S).symm⟩

/-! ### Graded homotopy equivalences -/

section Grading

variable {Γ : Type*} [AddCommGroup Γ] {Cg : ∀ S, Γ → Submodule R (C S)}
  {Cg' : ∀ S, Γ → Submodule R (C' S)} {e : Γ}

variable (Cg Cg' e) in
/-- A homotopy equivalence of hypercubes is **graded**, for gradings `Cg` and `Cg'` of the vertex
modules and the step `e`, when its two maps of hypercubes are graded and its two homotopies are
graded (`TauCeti.ChainHypercube.Hom.IsGraded`,
`TauCeti.ChainHypercube.Hom.Homotopy.IsGraded`). Equivalently, its total maps have degree zero and
its total homotopies degree `e` for the total gradings
(`TauCeti.ChainHypercube.HomotopyEquiv.isGraded_iff_isGraded_total`). -/
structure IsGraded (E : HomotopyEquiv H H') : Prop where
  /-- The forward map is graded. -/
  hom : E.hom.IsGraded Cg Cg' e
  /-- The inverse is graded. -/
  inv : E.inv.IsGraded Cg' Cg e
  /-- The homotopy from `inv ∘ hom` to the identity is graded. -/
  homotopyHomInvId : E.homotopyHomInvId.IsGraded Cg Cg e
  /-- The homotopy from `hom ∘ inv` to the identity is graded. -/
  homotopyInvHomId : E.homotopyInvHomId.IsGraded Cg' Cg' e

variable (H Cg e) in
/-- The identity homotopy equivalence of a hypercube is graded. -/
theorem isGraded_refl : (refl H).IsGraded Cg Cg e where
  hom := Hom.isGraded_id
  inv := Hom.isGraded_id
  homotopyHomInvId := Hom.Homotopy.isGraded_iff.2 fun S T ↦ by
    rw [arrow_refl_homotopyHomInvId]
    exact LinearMap.isHomogeneous_zero _ _ _
  homotopyInvHomId := Hom.Homotopy.isGraded_iff.2 fun S T ↦ by
    rw [arrow_refl_homotopyInvHomId]
    exact LinearMap.isHomogeneous_zero _ _ _

/-- The inverse of a homotopy equivalence of hypercubes is graded exactly when the equivalence
is. -/
@[simp]
theorem isGraded_symm {E : HomotopyEquiv H H'} :
    E.symm.IsGraded Cg' Cg e ↔ E.IsGraded Cg Cg' e :=
  ⟨fun h ↦ ⟨h.inv, h.hom, h.homotopyInvHomId, h.homotopyHomInvId⟩,
    fun h ↦ ⟨h.inv, h.hom, h.homotopyInvHomId, h.homotopyHomInvId⟩⟩

/-- The inverse of a graded homotopy equivalence of hypercubes is graded. -/
theorem IsGraded.symm {E : HomotopyEquiv H H'} (h : E.IsGraded Cg Cg' e) :
    E.symm.IsGraded Cg' Cg e :=
  isGraded_symm.2 h

/-- **A homotopy equivalence of hypercubes is graded exactly when its total homotopy equivalence
is graded**, for the total gradings, with homotopies of degree `e`. -/
theorem isGraded_iff_isGraded_total {E : HomotopyEquiv H H'} :
    E.IsGraded Cg Cg' e ↔ E.total.IsGraded (totalGrading Cg e) (totalGrading Cg' e) e := by
  constructor
  · intro h
    exact ⟨Hom.isGraded_iff_isHomogeneous_total.1 h.hom,
      Hom.isGraded_iff_isHomogeneous_total.1 h.inv,
      Hom.Homotopy.isGraded_iff_isHomogeneous_total.1 h.homotopyHomInvId,
      Hom.Homotopy.isGraded_iff_isHomogeneous_total.1 h.homotopyInvHomId⟩
  · intro h
    exact ⟨Hom.isGraded_iff_isHomogeneous_total.2 h.hom,
      Hom.isGraded_iff_isHomogeneous_total.2 h.inv,
      Hom.Homotopy.isGraded_iff_isHomogeneous_total.2 h.homotopyHomInvId,
      Hom.Homotopy.isGraded_iff_isHomogeneous_total.2 h.homotopyInvHomId⟩

/-- The total homotopy equivalence of a graded homotopy equivalence of hypercubes is graded, for
the total gradings, with homotopies of degree `e`. -/
theorem IsGraded.total {E : HomotopyEquiv H H'} (h : E.IsGraded Cg Cg' e) :
    E.total.IsGraded (totalGrading Cg e) (totalGrading Cg' e) e :=
  isGraded_iff_isGraded_total.1 h

/-- The vertex homotopy equivalences of a graded homotopy equivalence of hypercubes are graded,
with homotopies of degree `e`. -/
theorem IsGraded.vertex {E : HomotopyEquiv H H'} (h : E.IsGraded Cg Cg' e) (S : Finset ι) :
    (E.vertex S).IsGraded (Cg S) (Cg' S) e where
  hom := by simpa using Hom.isGraded_iff.1 h.hom S S
  inv := by simpa using Hom.isGraded_iff.1 h.inv S S
  homotopyHomInvId := by simpa using Hom.Homotopy.isGraded_iff.1 h.homotopyHomInvId S S
  homotopyInvHomId := by simpa using Hom.Homotopy.isGraded_iff.1 h.homotopyInvHomId S S

end Grading

end HomotopyEquiv

end TauCeti.ChainHypercube

/-! ### Gradings of mapping cones and of the comparison principle -/

namespace TauCeti.ChainHypercube

open Finset

variable {R ι Γ : Type*} [Ring R] [Fintype ι] [AddCommGroup Γ]
  {C C' : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'}
  {Cg : ∀ S, Γ → Submodule R (C S)} {Cg' : ∀ S, Γ → Submodule R (C' S)} {e : Γ}

namespace Hom

/-- **The grading of the mapping cone of a map of hypercubes.** The mapping cone of `F : H → H'`
is graded, with step `e`, by the product of the shift of `Cg S` by `-e` and `Cg' S` at each vertex
`S`, in which an element of degree `p` of `C S` has degree `p + e`, exactly when `H` and `H'` are
graded and `F` is graded: the shift turns the degree `(|T| - |S|) • e` of the components of `F`
into the degree `(|T| - |S| - 1) • e` of the arrows of the cone. -/
theorem isGraded_cone_iff {F : Hom H H'} :
    F.cone.IsGraded (fun S ↦ Graded.prod (Graded.shift (Cg S) (-e)) (Cg' S)) e ↔
      H.IsGraded Cg e ∧ H'.IsGraded Cg' e ∧ F.IsGraded Cg Cg' e := by
  simp only [ChainHypercube.isGraded_iff, isGraded_iff, LinearMap.isHomogeneous_def,
    Graded.mem_prod, Graded.shift_apply, arrow_cone_apply, Prod.forall]
  constructor
  · intro h
    refine ⟨fun S T p x hx ↦ ?_, fun S T p y hy ↦ ?_, fun S T p x hx ↦ ?_⟩
    · -- The arrows of `H` are read off the first component of the cone on `(x, 0)`.
      have h₁ := (h S T (p + e) x 0 ⟨by rwa [add_neg_cancel_right], zero_mem _⟩).1
      rw [neg_mem_iff] at h₁
      convert h₁ using 2
      abel
    · -- The arrows of `H'` are read off the second component of the cone on `(0, y)`.
      have h₂ := (h S T p 0 y ⟨zero_mem _, hy⟩).2
      rwa [map_zero, zero_add] at h₂
    · -- The components of `F` are read off the second component of the cone on `(x, 0)`.
      have h₂ := (h S T (p + e) x 0 ⟨by rwa [add_neg_cancel_right], zero_mem _⟩).2
      rw [map_zero, add_zero] at h₂
      convert h₂ using 2
      module
  · rintro ⟨hH, hH', hF⟩ S T p x y ⟨hx, hy⟩
    refine ⟨neg_mem ?_, add_mem ?_ (hH' S T p y hy)⟩
    · convert hH S T _ x hx using 2
      abel
    · convert hF S T _ x hx using 2
      module

end Hom

variable [DecidableEq ι]

namespace HomotopyEquiv

section OfVertex

variable {F : Hom H H'} {E : ∀ S, LinearHomotopyEquiv (H.arrow S S) (H'.arrow S S)}
  {hE : ∀ S, (E S).hom = F.arrow S S}

/-- The contracting homotopy of the mapping cone of a graded map of hypercubes whose vertex maps are
graded homotopy equivalences is graded. -/
private theorem isGraded_coneHomotopy (hH : H.IsGraded Cg e) (hH' : H'.IsGraded Cg' e)
    (hF : F.IsGraded Cg Cg' e) (hEg : ∀ S, (E S).IsGraded (Cg S) (Cg' S) e) :
    (coneHomotopy F E hE).IsGraded (fun S ↦ Graded.prod (Graded.shift (Cg S) (-e)) (Cg' S))
      (fun S ↦ Graded.prod (Graded.shift (Cg S) (-e)) (Cg' S)) e :=
  IsGraded.transferHomotopy (Hom.isGraded_cone_iff.2 ⟨hH, hH', hF⟩) fun S ↦ by
    rw [coneVertexContraction, LinearSpecialContraction.copy_homotopy]
    exact (hEg S).isHomogeneous_coneContraction_homotopy (hH.isHomogeneous_arrow_self S)
      (hH'.isHomogeneous_arrow_self S) _ _

/-- **Graded vertexwise homotopy equivalences give a graded homotopy equivalence of hypercubes.**
Let `H` and `H'` be graded hypercubes and `F : H → H'` a graded map of hypercubes whose vertex maps
`F_{S,S}` are the forward maps of graded homotopy equivalences `E S` of the vertex complexes, with
inverses of degree zero and homotopies of degree `e`. Then the homotopy equivalence of hypercubes
`TauCeti.ChainHypercube.HomotopyEquiv.ofVertex` extending `F` is graded: the higher components of
its inverse and of its homotopies have the degrees `(|T| - |S|) • e` and `(|T| - |S| + 1) • e`
required of maps and homotopies of graded hypercubes. So it is a homotopy equivalence of the total
complexes for their total gradings (`TauCeti.ChainHypercube.HomotopyEquiv.IsGraded.total`). -/
theorem isGraded_ofVertex (hH : H.IsGraded Cg e) (hH' : H'.IsGraded Cg' e)
    (hF : F.IsGraded Cg Cg' e) (hEg : ∀ S, (E S).IsGraded (Cg S) (Cg' S) e) :
    (ofVertex F E hE).IsGraded Cg Cg' e := by
  have hK := Hom.Homotopy.isGraded_iff.1 (isGraded_coneHomotopy (hE := hE) hH hH' hF hEg)
  -- Each component is a block of the contracting homotopy `K` of the cone, of degree
  -- `(|T| - |S| + 1) • e`, between the factors `C` (shifted by `-e`) and `C'` of the cone.
  refine ⟨hF, Hom.isGraded_iff.2 fun S T ↦ ?_, Hom.Homotopy.isGraded_iff.2 fun S T ↦ ?_,
    Hom.Homotopy.isGraded_iff.2 fun S T ↦ ?_⟩
  · rw [arrow_ofVertex_inv]
    have h := (LinearMap.isHomogeneous_fst (Graded.shift (Cg T) (-e)) (Cg' T)).comp
      ((hK S T).comp (LinearMap.isHomogeneous_inr (Graded.shift (Cg S) (-e)) (Cg' S)))
    rw [LinearMap.isHomogeneous_shift_target_iff] at h
    convert h using 1
    module
  · rw [arrow_ofVertex_homotopyHomInvId]
    have hl := LinearMap.isHomogeneous_inl (Graded.shift (Cg S) (-e)) (Cg' S)
    rw [LinearMap.isHomogeneous_shift_source_iff] at hl
    have h := (LinearMap.isHomogeneous_fst (Graded.shift (Cg T) (-e)) (Cg' T)).comp
      ((hK S T).comp hl)
    rw [LinearMap.isHomogeneous_shift_target_iff] at h
    convert h using 1
    module
  · rw [arrow_ofVertex_homotopyInvHomId]
    have h := (LinearMap.isHomogeneous_snd (Graded.shift (Cg T) (-e)) (Cg' T)).comp
      ((hK S T).comp (LinearMap.isHomogeneous_inr (Graded.shift (Cg S) (-e)) (Cg' S)))
    convert h.neg using 1
    module

end OfVertex

/-- **A graded map of graded hypercubes is the forward map of a graded homotopy equivalence of
hypercubes exactly when each of its vertex maps is the forward map of a graded homotopy
equivalence of the vertex complexes**, with homotopies of degree `e`. This is the graded form of
`TauCeti.ChainHypercube.HomotopyEquiv.exists_hom_eq_iff`. -/
theorem exists_isGraded_hom_eq_iff (hH : H.IsGraded Cg e) (hH' : H'.IsGraded Cg' e)
    {F : Hom H H'} (hF : F.IsGraded Cg Cg' e) :
    (∃ E : HomotopyEquiv H H', E.IsGraded Cg Cg' e ∧ E.hom = F) ↔
      ∀ S, ∃ E : LinearHomotopyEquiv (H.arrow S S) (H'.arrow S S),
        E.IsGraded (Cg S) (Cg' S) e ∧ E.hom = F.arrow S S := by
  refine ⟨fun ⟨E, hEg, hE⟩ S ↦ ⟨E.vertex S, hEg.vertex S, by rw [vertex_hom, hE]⟩, fun h ↦ ?_⟩
  choose E hEg hE using h
  exact ⟨ofVertex F E hE, isGraded_ofVertex hH hH' hF hEg, ofVertex_hom F E hE⟩

end HomotopyEquiv

end TauCeti.ChainHypercube
