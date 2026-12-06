/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.SquareZero
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy equivalences of modules with a differential and their mapping cones

A *homotopy equivalence* between a module `M` with an endomorphism `dM` and a module `N` with an
endomorphism `dN` consists of linear maps `f : M → N` and `g : N → M` commuting with the
endomorphisms and homotopies `h` on `M` and `k` on `N` with

`g f - 1 = dM h + h dM`,   `f g - 1 = dN k + k dN`

(`TauCeti.LinearHomotopyEquiv`). This is the ungraded form of `HomotopyEquiv`, in the conventions
of `TauCeti.LinearSpecialContraction`: the endomorphisms are odd, the maps commute with them and
the homotopies are again odd. A contraction is a homotopy equivalence between the retract and the
module it retracts (`TauCeti.LinearContraction.toLinearHomotopyEquiv`).

The mapping cone of a map `f : M → N` commuting with the endomorphisms is `M × N` with the
square-zero endomorphism `(x, y) ↦ (-dM x, f x + dN y)` (`LinearMap.mappingCone`). The mapping
cone of a homotopy equivalence is contractible: it is a special contraction onto the zero module
(`TauCeti.LinearHomotopyEquiv.coneContraction`). The contracting homotopy is the normalization of
the homotopy

`(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`,   `φ = k f - f h`,

where the correction `φ g` and `φ h` to the naive block homotopy `(g y + h x, -k y)` accounts for
the homotopies `h` and `k` not being compatible with each other. The same correction appears for
curved differential graded right modules, in
`TauCeti.CurvedDGRightModuleCat.coneHomotopyContraction`. This is the vertexwise input to the
comparison of hypercubes of chain complexes whose vertex maps are homotopy equivalences
(`TauCeti.Algebra.Homology.Hypercube.HomotopyEquiv`).

## Main definitions

* `TauCeti.LinearHomotopyEquiv dM dN`: the homotopy equivalences from `(M, dM)` to `(N, dN)`.
* `TauCeti.LinearContraction.toLinearHomotopyEquiv`: the homotopy equivalence underlying a
  contraction.
* `TauCeti.LinearHomotopyEquiv.coneContraction`: the contraction of the mapping cone of a homotopy
  equivalence onto zero.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, 1994, §1.5 (mapping cones).
-/

public section

namespace TauCeti

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A **homotopy equivalence** from a module `M` with an endomorphism `dM` to a module `N` with an
endomorphism `dN`: maps `hom : M → N` and `inv : N → M` commuting with the endomorphisms, and
homotopies with `inv ∘ hom - 1 = dM h + h dM` on `M` and `hom ∘ inv - 1 = dN k + k dN` on `N`. -/
@[ext]
structure LinearHomotopyEquiv (dM : Module.End R M) (dN : Module.End R N) where
  /-- The forward map. -/
  hom : M →ₗ[R] N
  /-- The homotopy inverse. -/
  inv : N →ₗ[R] M
  /-- The forward map commutes with the endomorphisms. -/
  dN_comp_hom : dN ∘ₗ hom = hom ∘ₗ dM
  /-- The homotopy inverse commutes with the endomorphisms. -/
  dM_comp_inv : dM ∘ₗ inv = inv ∘ₗ dN
  /-- The homotopy from `inv ∘ hom` to the identity of `M`. -/
  homotopyHomInvId : Module.End R M
  /-- The homotopy from `hom ∘ inv` to the identity of `N`. -/
  homotopyInvHomId : Module.End R N
  /-- `inv ∘ hom - 1 = dM h + h dM`. -/
  inv_comp_hom_sub_id :
    inv ∘ₗ hom - LinearMap.id = dM ∘ₗ homotopyHomInvId + homotopyHomInvId ∘ₗ dM
  /-- `hom ∘ inv - 1 = dN k + k dN`. -/
  hom_comp_inv_sub_id :
    hom ∘ₗ inv - LinearMap.id = dN ∘ₗ homotopyInvHomId + homotopyInvHomId ∘ₗ dN

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} (e : LinearHomotopyEquiv dM dN)

/-- Elementwise form of `LinearHomotopyEquiv.dN_comp_hom`. -/
theorem dN_hom_apply (x : M) : dN (e.hom x) = e.hom (dM x) :=
  LinearMap.congr_fun e.dN_comp_hom x

/-- Elementwise form of `LinearHomotopyEquiv.dM_comp_inv`. -/
theorem dM_inv_apply (y : N) : dM (e.inv y) = e.inv (dN y) :=
  LinearMap.congr_fun e.dM_comp_inv y

/-- `inv (hom x) = x + dM (h x) + h (dM x)`. -/
theorem inv_hom_apply (x : M) :
    e.inv (e.hom x) = x + dM (e.homotopyHomInvId x) + e.homotopyHomInvId (dM x) := by
  have h := LinearMap.congr_fun e.inv_comp_hom_sub_id x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.add_apply] at h
  rw [add_assoc, ← h, add_sub_cancel]

/-- `hom (inv y) = y + dN (k y) + k (dN y)`. -/
theorem hom_inv_apply (y : N) :
    e.hom (e.inv y) = y + dN (e.homotopyInvHomId y) + e.homotopyInvHomId (dN y) := by
  have h := LinearMap.congr_fun e.hom_comp_inv_sub_id y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.add_apply] at h
  rw [add_assoc, ← h, add_sub_cancel]

variable (dM) in
/-- The identity homotopy equivalence, with zero homotopies. -/
def refl : LinearHomotopyEquiv dM dM where
  hom := LinearMap.id
  inv := LinearMap.id
  dN_comp_hom := by simp
  dM_comp_inv := by simp
  homotopyHomInvId := 0
  homotopyInvHomId := 0
  inv_comp_hom_sub_id := by simp
  hom_comp_inv_sub_id := by simp

@[simp] theorem refl_hom : (refl dM).hom = LinearMap.id := (rfl)

@[simp] theorem refl_inv : (refl dM).inv = LinearMap.id := (rfl)

/-- The inverse homotopy equivalence, exchanging the maps and the homotopies. -/
def symm : LinearHomotopyEquiv dN dM where
  hom := e.inv
  inv := e.hom
  dN_comp_hom := e.dM_comp_inv
  dM_comp_inv := e.dN_comp_hom
  homotopyHomInvId := e.homotopyInvHomId
  homotopyInvHomId := e.homotopyHomInvId
  inv_comp_hom_sub_id := e.hom_comp_inv_sub_id
  hom_comp_inv_sub_id := e.inv_comp_hom_sub_id

@[simp] theorem symm_hom : e.symm.hom = e.inv := (rfl)

@[simp] theorem symm_inv : e.symm.inv = e.hom := (rfl)

@[simp] theorem symm_symm : e.symm.symm = e := (rfl)

end LinearHomotopyEquiv

/-- **A contraction is a homotopy equivalence**: a contraction of `(M, dM)` onto `(N, dN)` gives
the homotopy equivalence from `(N, dN)` to `(M, dM)` whose forward map is the inclusion and whose
inverse is the projection, with the zero homotopy on `N` and the negative of the contracting
homotopy on `M`. -/
def LinearContraction.toLinearHomotopyEquiv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : LinearHomotopyEquiv dN dM where
  hom := c.incl
  inv := c.proj
  dN_comp_hom := c.dM_comp_incl
  dM_comp_inv := c.proj_comp_dM.symm
  homotopyHomInvId := 0
  homotopyInvHomId := -c.homotopy
  inv_comp_hom_sub_id := by simp
  hom_comp_inv_sub_id := by
    rw [c.incl_comp_proj, LinearMap.comp_neg, LinearMap.neg_comp, sub_sub_cancel_left, neg_add]

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_hom {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.hom = c.incl :=
  (rfl)

@[simp]
theorem LinearContraction.toLinearHomotopyEquiv_inv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) : c.toLinearHomotopyEquiv.inv = c.proj :=
  (rfl)

/-! ### The mapping cone of a homotopy equivalence -/

namespace LinearHomotopyEquiv

variable {dM : Module.End R M} {dN : Module.End R N} (e : LinearHomotopyEquiv dM dN)

/-- The correction term `φ = k f - f h` of the cone homotopy. It anticommutes with the
endomorphisms (`LinearHomotopyEquiv.dN_conePhi_apply`). -/
private def conePhi : M →ₗ[R] N :=
  e.homotopyInvHomId ∘ₗ e.hom - e.hom ∘ₗ e.homotopyHomInvId

private theorem conePhi_apply (x : M) :
    e.conePhi x = e.homotopyInvHomId (e.hom x) - e.hom (e.homotopyHomInvId x) :=
  (rfl)

/-- `dN φ + φ dM = 0`. -/
private theorem dN_conePhi_apply (x : M) : dN (e.conePhi x) = -e.conePhi (dM x) := by
  have h₁ := e.hom_inv_apply (e.hom x)
  have h₂ := congrArg e.hom (e.inv_hom_apply x)
  rw [e.dN_hom_apply] at h₁
  rw [map_add, map_add, ← e.dN_hom_apply] at h₂
  rw [conePhi_apply, conePhi_apply, map_sub]
  linear_combination (norm := abel) h₂ - h₁

/-- The contracting homotopy of the mapping cone before normalization,
`(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`. -/
private def coneHomotopy : Module.End R (M × N) :=
  (e.inv ∘ₗ LinearMap.snd R M N + e.homotopyHomInvId ∘ₗ LinearMap.fst R M N).prod
    (-(e.homotopyInvHomId ∘ₗ LinearMap.snd R M N) + e.conePhi ∘ₗ e.inv ∘ₗ LinearMap.snd R M N +
      e.conePhi ∘ₗ e.homotopyHomInvId ∘ₗ LinearMap.fst R M N)

private theorem coneHomotopy_apply (x : M × N) :
    e.coneHomotopy x = (e.inv x.2 + e.homotopyHomInvId x.1, -e.homotopyInvHomId x.2 +
      e.conePhi (e.inv x.2) + e.conePhi (e.homotopyHomInvId x.1)) :=
  (rfl)

private theorem mappingCone_comp_coneHomotopy_add :
    LinearMap.mappingCone dM dN e.hom ∘ₗ e.coneHomotopy +
      e.coneHomotopy ∘ₗ LinearMap.mappingCone dM dN e.hom = LinearMap.id := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have hy := e.hom_inv_apply y
  have hx := e.inv_hom_apply x
  have hφy := e.dN_conePhi_apply (e.inv y)
  rw [e.dM_inv_apply] at hφy
  have hφx := e.dN_conePhi_apply (e.homotopyHomInvId x)
  have hφ := congrArg e.conePhi hx
  rw [map_add, map_add] at hφ
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, e.dM_inv_apply,
      Prod.fst_add]
    linear_combination (norm := abel) hx
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, coneHomotopy_apply,
      LinearMap.mappingCone_apply, LinearMap.id_apply, map_add, map_neg, e.dM_inv_apply,
      Prod.snd_add]
    rw [conePhi_apply e x] at hφ
    linear_combination (norm := abel) hy + hφy + hφx + hφ

/-- **The mapping cone of a homotopy equivalence is contractible**: a homotopy equivalence between
modules with square-zero endomorphisms gives a special contraction of its mapping cone
`(M × N, LinearMap.mappingCone dM dN hom)` onto the zero module. Its homotopy is the normalization
(`TauCeti.LinearContraction.normalize`) of `(x, y) ↦ (g y + h x, -k y + φ (g y) + φ (h x))`, where
`g` is the homotopy inverse, `h` and `k` are the homotopies and `φ = k ∘ hom - hom ∘ h`. -/
noncomputable def coneContraction (hM : dM ∘ₗ dM = 0) (hN : dN ∘ₗ dN = 0) :
    LinearSpecialContraction (LinearMap.mappingCone dM dN e.hom) (0 : Module.End R PUnit) :=
  LinearContraction.normalize
    { incl := 0
      proj := 0
      homotopy := e.coneHomotopy
      dM_comp_incl := by simp
      proj_comp_dM := by simp
      proj_comp_incl := Subsingleton.elim _ _
      dM_comp_homotopy_add_homotopy_comp_dM := by
        rw [e.mappingCone_comp_coneHomotopy_add, LinearMap.zero_comp, sub_zero] }
    (LinearMap.mappingCone_comp_self e.hom hM hN e.dN_comp_hom.symm)

end LinearHomotopyEquiv

end TauCeti
