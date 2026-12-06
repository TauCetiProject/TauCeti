/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# Chain homotopy equivalences of modules with an endomorphism

A *chain homotopy equivalence* between a module `M` with an endomorphism `d` and a module `N` with
an endomorphism `e` consists of chain maps `f : M → N` and `g : N → M`, `f ∘ d = e ∘ f` and
`g ∘ e = d ∘ g`, together with chain homotopies `h` on `M` and `k` on `N` with

`g ∘ f - 1 = d ∘ h + h ∘ d`,   `f ∘ g - 1 = e ∘ k + k ∘ e`

(`TauCeti.LinearHomotopyEquiv d e`). This is the ungraded form of `HomotopyEquiv`: the structure
records the four maps as linear maps, and the endomorphisms need not square to zero. Chain
homotopy equivalences form an equivalence relation: there is an identity
(`TauCeti.LinearHomotopyEquiv.refl`), an inverse (`TauCeti.LinearHomotopyEquiv.symm`) and a
composite (`TauCeti.LinearHomotopyEquiv.trans`). Filtered chain homotopy equivalences
(`LinearMap.FilteredHomotopyEquiv`) extend this structure.

## Main definitions

* `TauCeti.LinearHomotopyEquiv d e`: the chain homotopy equivalences from `(M, d)` to `(N, e)`.
* `TauCeti.LinearHomotopyEquiv.refl`, `TauCeti.LinearHomotopyEquiv.symm`,
  `TauCeti.LinearHomotopyEquiv.trans`: the identity, the inverse and the composite.
-/

public section

namespace TauCeti

variable {R M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

section Semiring

variable [Semiring R] [Module R M] [Module R N]

/-- A **chain homotopy equivalence** from a module `M` with an endomorphism `d` to a module `N`
with an endomorphism `e`: chain maps `hom : M → N` and `inv : N → M` with chain homotopies
`inv ∘ hom - 1 = d ∘ h + h ∘ d` on `M` and `hom ∘ inv - 1 = e ∘ k + k ∘ e` on `N`. -/
@[ext]
structure LinearHomotopyEquiv (d : Module.End R M) (e : Module.End R N) where
  /-- The chain map from `M` to `N`. -/
  hom : M →ₗ[R] N
  /-- The chain map from `N` to `M`. -/
  inv : N →ₗ[R] M
  /-- The chain homotopy from `inv ∘ hom` to the identity of `M`. -/
  homotopyHomInvId : Module.End R M
  /-- The chain homotopy from `hom ∘ inv` to the identity of `N`. -/
  homotopyInvHomId : Module.End R N
  /-- `hom` is a chain map: `hom ∘ d = e ∘ hom`. -/
  hom_comm : hom ∘ₗ d = e ∘ₗ hom
  /-- `inv` is a chain map: `inv ∘ e = d ∘ inv`. -/
  inv_comm : inv ∘ₗ e = d ∘ₗ inv
  /-- `inv ∘ hom - 1 = d ∘ h + h ∘ d`. -/
  homotopyHomInvId_comm :
    inv ∘ₗ hom - LinearMap.id = d ∘ₗ homotopyHomInvId + homotopyHomInvId ∘ₗ d
  /-- `hom ∘ inv - 1 = e ∘ k + k ∘ e`. -/
  homotopyInvHomId_comm :
    hom ∘ₗ inv - LinearMap.id = e ∘ₗ homotopyInvHomId + homotopyInvHomId ∘ₗ e

namespace LinearHomotopyEquiv

variable {d : Module.End R M} {e : Module.End R N} (E : LinearHomotopyEquiv d e)

/-- Elementwise form of `TauCeti.LinearHomotopyEquiv.hom_comm`. -/
theorem hom_comm_apply (x : M) : E.hom (d x) = e (E.hom x) :=
  LinearMap.congr_fun E.hom_comm x

/-- Elementwise form of `TauCeti.LinearHomotopyEquiv.inv_comm`. -/
theorem inv_comm_apply (y : N) : E.inv (e y) = d (E.inv y) :=
  LinearMap.congr_fun E.inv_comm y

/-- `inv (hom x) = x + d (h x) + h (d x)`. -/
theorem inv_hom_apply (x : M) :
    E.inv (E.hom x) = x + d (E.homotopyHomInvId x) + E.homotopyHomInvId (d x) := by
  have h := LinearMap.congr_fun E.homotopyHomInvId_comm x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.add_apply] at h
  rw [add_assoc, ← h, add_sub_cancel]

/-- `hom (inv y) = y + e (k y) + k (e y)`. -/
theorem hom_inv_apply (y : N) :
    E.hom (E.inv y) = y + e (E.homotopyInvHomId y) + E.homotopyInvHomId (e y) := by
  have h := LinearMap.congr_fun E.homotopyInvHomId_comm y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.add_apply] at h
  rw [add_assoc, ← h, add_sub_cancel]

variable (d) in
/-- The identity chain homotopy equivalence, with zero homotopies. -/
@[expose] def refl : LinearHomotopyEquiv d d where
  hom := LinearMap.id
  inv := LinearMap.id
  homotopyHomInvId := 0
  homotopyInvHomId := 0
  hom_comm := by rw [LinearMap.id_comp, LinearMap.comp_id]
  inv_comm := by rw [LinearMap.id_comp, LinearMap.comp_id]
  homotopyHomInvId_comm := by simp
  homotopyInvHomId_comm := by simp

/-- The chain map `hom` of the identity equivalence is the identity. -/
@[simp]
theorem refl_hom : (refl d).hom = LinearMap.id :=
  (rfl)

/-- The chain map `inv` of the identity equivalence is the identity. -/
@[simp]
theorem refl_inv : (refl d).inv = LinearMap.id :=
  (rfl)

/-- The homotopy `homotopyHomInvId` of the identity equivalence vanishes. -/
@[simp]
theorem refl_homotopyHomInvId : (refl d).homotopyHomInvId = 0 :=
  (rfl)

/-- The homotopy `homotopyInvHomId` of the identity equivalence vanishes. -/
@[simp]
theorem refl_homotopyInvHomId : (refl d).homotopyInvHomId = 0 :=
  (rfl)

/-- The inverse of a chain homotopy equivalence, exchanging the two chain maps and the two
homotopies. -/
@[expose] def symm : LinearHomotopyEquiv e d where
  hom := E.inv
  inv := E.hom
  homotopyHomInvId := E.homotopyInvHomId
  homotopyInvHomId := E.homotopyHomInvId
  hom_comm := E.inv_comm
  inv_comm := E.hom_comm
  homotopyHomInvId_comm := E.homotopyInvHomId_comm
  homotopyInvHomId_comm := E.homotopyHomInvId_comm

/-- The chain map `hom` of the inverse equivalence is `inv`. -/
@[simp]
theorem symm_hom : E.symm.hom = E.inv :=
  (rfl)

/-- The chain map `inv` of the inverse equivalence is `hom`. -/
@[simp]
theorem symm_inv : E.symm.inv = E.hom :=
  (rfl)

/-- The inverse equivalence exchanges the two homotopies. -/
@[simp]
theorem symm_homotopyHomInvId : E.symm.homotopyHomInvId = E.homotopyInvHomId :=
  (rfl)

/-- The inverse equivalence exchanges the two homotopies. -/
@[simp]
theorem symm_homotopyInvHomId : E.symm.homotopyInvHomId = E.homotopyHomInvId :=
  (rfl)

/-- The inverse of the inverse is the original equivalence. -/
@[simp]
theorem symm_symm : E.symm.symm = E :=
  (rfl)

end LinearHomotopyEquiv

end Semiring

section Ring

variable [Ring R] [Module R M] [Module R N] [Module R P]

namespace LinearHomotopyEquiv

variable {d : Module.End R M} {e : Module.End R N} {q : Module.End R P}
  (E : LinearHomotopyEquiv d e) (E' : LinearHomotopyEquiv e q)

/-- The composite of two chain homotopy equivalences. -/
@[expose] def trans : LinearHomotopyEquiv d q where
  hom := E'.hom ∘ₗ E.hom
  inv := E.inv ∘ₗ E'.inv
  homotopyHomInvId := E.homotopyHomInvId + E.inv ∘ₗ E'.homotopyHomInvId ∘ₗ E.hom
  homotopyInvHomId := E'.homotopyInvHomId + E'.hom ∘ₗ E.homotopyInvHomId ∘ₗ E'.inv
  hom_comm := by
    rw [LinearMap.comp_assoc, E.hom_comm, ← LinearMap.comp_assoc, E'.hom_comm,
      LinearMap.comp_assoc]
  inv_comm := by
    rw [LinearMap.comp_assoc, E'.inv_comm, ← LinearMap.comp_assoc, E.inv_comm,
      LinearMap.comp_assoc]
  homotopyHomInvId_comm := LinearMap.comp_comp_sub_id_eq_of_sub_id_eq E.hom_comm E.inv_comm
    E.homotopyHomInvId_comm E'.homotopyHomInvId_comm
  homotopyInvHomId_comm := LinearMap.comp_comp_sub_id_eq_of_sub_id_eq E'.inv_comm E'.hom_comm
    E'.homotopyInvHomId_comm E.homotopyInvHomId_comm

/-- The chain map `hom` of a composite is the composite of the chain maps `hom`. -/
@[simp]
theorem trans_hom : (E.trans E').hom = E'.hom ∘ₗ E.hom :=
  (rfl)

/-- The chain map `inv` of a composite is the composite of the chain maps `inv`. -/
@[simp]
theorem trans_inv : (E.trans E').inv = E.inv ∘ₗ E'.inv :=
  (rfl)

/-- The homotopy `homotopyHomInvId` of a composite. -/
@[simp]
theorem trans_homotopyHomInvId :
    (E.trans E').homotopyHomInvId =
      E.homotopyHomInvId + E.inv ∘ₗ E'.homotopyHomInvId ∘ₗ E.hom :=
  (rfl)

/-- The homotopy `homotopyInvHomId` of a composite. -/
@[simp]
theorem trans_homotopyInvHomId :
    (E.trans E').homotopyInvHomId =
      E'.homotopyInvHomId + E'.hom ∘ₗ E.homotopyInvHomId ∘ₗ E'.inv :=
  (rfl)

end LinearHomotopyEquiv

end Ring

end TauCeti
