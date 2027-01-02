/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.LinearAlgebra.Graded.Shift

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
composite (`TauCeti.LinearHomotopyEquiv.trans`). An isomorphism of complexes is a chain homotopy
equivalence (`TauCeti.LinearHomotopyEquiv.ofLinearEquiv`), and tensoring the maps and homotopies
with a module gives a chain homotopy equivalence of the tensored complexes
(`TauCeti.LinearHomotopyEquiv.rTensor`). Filtered chain homotopy equivalences
(`LinearMap.FilteredHomotopyEquiv`) extend this structure.

For gradings `𝒜` of `M` and `ℬ` of `N` by families of submodules, a chain homotopy equivalence is
graded with homotopies of degree `c` (`TauCeti.LinearHomotopyEquiv.IsGraded`) when its chain maps
have degree zero and its homotopies degree `c`, in the sense of `LinearMap.IsHomogeneous`; when `d`
and `e` have degree `-c`, these are the homotopy equivalences of graded complexes. The identity,
inverses and composites of graded equivalences are graded, as are isomorphisms of complexes of
degree zero (`TauCeti.LinearHomotopyEquiv.isGraded_ofLinearEquiv`) and tensor products of graded
equivalences with an internally graded module, for the total gradings
(`TauCeti.LinearHomotopyEquiv.IsGraded.rTensor`). Shifting both gradings by the same amount does
not change whether an equivalence is graded (`TauCeti.LinearHomotopyEquiv.isGraded_shift_iff`).

## Main definitions

* `TauCeti.LinearHomotopyEquiv d e`: the chain homotopy equivalences from `(M, d)` to `(N, e)`.
* `TauCeti.LinearHomotopyEquiv.refl`, `TauCeti.LinearHomotopyEquiv.symm`,
  `TauCeti.LinearHomotopyEquiv.trans`: the identity, the inverse and the composite.
* `TauCeti.LinearHomotopyEquiv.ofLinearEquiv`: an isomorphism of complexes, with zero homotopies.
* `TauCeti.LinearHomotopyEquiv.rTensor`: the tensor product of an equivalence with a module.
* `TauCeti.LinearHomotopyEquiv.IsGraded`: a chain homotopy equivalence whose maps have degree zero
  and whose homotopies have degree `c`.
* `TauCeti.LinearHomotopyEquiv.homologyEquiv`: the induced isomorphism on homology, when the
  endomorphisms square to zero.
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
def refl : LinearHomotopyEquiv d d where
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
def symm : LinearHomotopyEquiv e d where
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

section OfLinearEquiv

variable (f : M ≃ₗ[R] N) (hf : f.toLinearMap ∘ₗ d = e ∘ₗ f.toLinearMap)

include hf in
/-- An isomorphism of complexes, a linear equivalence `f` with `f ∘ d = e ∘ f`, is a chain
homotopy equivalence, with inverse `f.symm` and zero homotopies. -/
@[expose] def ofLinearEquiv : LinearHomotopyEquiv d e where
  hom := f.toLinearMap
  inv := f.symm.toLinearMap
  homotopyHomInvId := 0
  homotopyInvHomId := 0
  hom_comm := hf
  inv_comm := by
    ext y
    apply f.injective
    simpa using (congr($hf (f.symm y))).symm
  homotopyHomInvId_comm := by simp
  homotopyInvHomId_comm := by simp

@[simp]
theorem ofLinearEquiv_hom : (ofLinearEquiv f hf).hom = f.toLinearMap :=
  (rfl)

@[simp]
theorem ofLinearEquiv_inv : (ofLinearEquiv f hf).inv = f.symm.toLinearMap :=
  (rfl)

@[simp]
theorem ofLinearEquiv_homotopyHomInvId : (ofLinearEquiv f hf).homotopyHomInvId = 0 :=
  (rfl)

@[simp]
theorem ofLinearEquiv_homotopyInvHomId : (ofLinearEquiv f hf).homotopyInvHomId = 0 :=
  (rfl)

end OfLinearEquiv

/-! ### Graded homotopy equivalences -/

section Grading

variable {ι : Type*} [AddZeroClass ι] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {c : ι}

variable (𝒜 ℬ c) in
/-- A chain homotopy equivalence is **graded**, for gradings `𝒜` of `M` and `ℬ` of `N` and a
degree `c`, when its chain maps `hom` and `inv` have degree zero and its two homotopies have
degree `c`. When `d` and `e` have degree `-c`, these are the homotopy equivalences of graded
complexes: the relations `inv ∘ hom - 1 = d ∘ h + h ∘ d` and `hom ∘ inv - 1 = e ∘ k + k ∘ e` then
hold between maps of degree zero. -/
structure IsGraded : Prop where
  /-- The chain map `hom` has degree zero. -/
  hom : LinearMap.IsHomogeneous E.hom 𝒜 ℬ 0
  /-- The chain map `inv` has degree zero. -/
  inv : LinearMap.IsHomogeneous E.inv ℬ 𝒜 0
  /-- The homotopy on `M` has degree `c`. -/
  homotopyHomInvId : LinearMap.IsHomogeneous E.homotopyHomInvId 𝒜 𝒜 c
  /-- The homotopy on `N` has degree `c`. -/
  homotopyInvHomId : LinearMap.IsHomogeneous E.homotopyInvHomId ℬ ℬ c

variable (d 𝒜 c) in
/-- The identity chain homotopy equivalence is graded. -/
theorem isGraded_refl : (refl d).IsGraded 𝒜 𝒜 c where
  hom := LinearMap.isHomogeneous_id 𝒜
  inv := LinearMap.isHomogeneous_id 𝒜
  homotopyHomInvId := LinearMap.isHomogeneous_zero 𝒜 𝒜 c
  homotopyInvHomId := LinearMap.isHomogeneous_zero 𝒜 𝒜 c

/-- The inverse of a chain homotopy equivalence is graded exactly when the equivalence is. -/
@[simp]
theorem isGraded_symm : E.symm.IsGraded ℬ 𝒜 c ↔ E.IsGraded 𝒜 ℬ c :=
  ⟨fun h ↦ ⟨h.inv, h.hom, h.homotopyInvHomId, h.homotopyHomInvId⟩,
    fun h ↦ ⟨h.inv, h.hom, h.homotopyInvHomId, h.homotopyHomInvId⟩⟩

/-- The inverse of a graded chain homotopy equivalence is graded. -/
theorem IsGraded.symm (h : E.IsGraded 𝒜 ℬ c) : E.symm.IsGraded ℬ 𝒜 c :=
  E.isGraded_symm.2 h

/-- Shifting both gradings by the same amount `s` does not change whether a chain homotopy
equivalence is graded. -/
@[simp]
theorem isGraded_shift_iff {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {c s : ι} :
    E.IsGraded (Graded.shift 𝒜 s) (Graded.shift ℬ s) c ↔ E.IsGraded 𝒜 ℬ c := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩

/-- An isomorphism of complexes is a graded chain homotopy equivalence when the linear equivalence
and its inverse have degree zero; its zero homotopies have every degree `c`. -/
theorem isGraded_ofLinearEquiv {f : M ≃ₗ[R] N} (hf : f.toLinearMap ∘ₗ d = e ∘ₗ f.toLinearMap)
    (h : LinearMap.IsHomogeneous f.toLinearMap 𝒜 ℬ 0)
    (h' : LinearMap.IsHomogeneous f.symm.toLinearMap ℬ 𝒜 0) :
    (ofLinearEquiv f hf).IsGraded 𝒜 ℬ c where
  hom := h
  inv := h'
  homotopyHomInvId := LinearMap.isHomogeneous_zero 𝒜 𝒜 c
  homotopyInvHomId := LinearMap.isHomogeneous_zero ℬ ℬ c

end Grading

section Trans

variable [Module R P] {q : Module.End R P} (E' : LinearHomotopyEquiv e q)

/-- The composite of two chain homotopy equivalences. -/
def trans : LinearHomotopyEquiv d q where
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

end Trans

end LinearHomotopyEquiv

end Semiring

section Ring

variable [Ring R] [Module R M] [Module R N] [Module R P]

namespace LinearHomotopyEquiv

variable {d : Module.End R M} {e : Module.End R N} {q : Module.End R P}
  (E : LinearHomotopyEquiv d e) (E' : LinearHomotopyEquiv e q)

section Homology

variable (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)

/-- **A chain homotopy equivalence induces an isomorphism on homology** when the endomorphisms
square to zero: the maps induced by its two chain maps are mutually inverse. This is
`LinearMap.homologyEquivOfHomotopy`. -/
noncomputable def homologyEquiv : d.homology hd ≃ₗ[R] e.homology he :=
  LinearMap.homologyEquivOfHomotopy E.hom E.inv hd he E.hom_comm E.inv_comm
    ⟨_, E.homotopyHomInvId_comm⟩ ⟨_, E.homotopyInvHomId_comm⟩

/-- The isomorphism of homologies is the map induced by the chain map `hom`. -/
@[simp]
theorem homologyEquiv_apply (c : d.homology hd) :
    E.homologyEquiv hd he c = LinearMap.homologyMap E.hom hd he E.hom_comm c :=
  LinearMap.homologyEquivOfHomotopy_apply _ _ _ _ _ _ _ _ c

/-- The inverse isomorphism of homologies is the map induced by the chain map `inv`. -/
@[simp]
theorem homologyEquiv_symm_apply (c : e.homology he) :
    (E.homologyEquiv hd he).symm c = LinearMap.homologyMap E.inv he hd E.inv_comm c :=
  LinearMap.homologyEquivOfHomotopy_symm_apply _ _ _ _ _ _ _ _ c

/-- The inverse equivalence induces the inverse isomorphism of homologies. -/
@[simp]
theorem homologyEquiv_symm : E.symm.homologyEquiv he hd = (E.homologyEquiv hd he).symm := by
  ext c
  simp

variable (d) in
/-- The identity induces the identity on homology. -/
@[simp]
theorem homologyEquiv_refl : (refl d).homologyEquiv hd hd = LinearEquiv.refl R (d.homology hd) := by
  ext c
  simp

/-- A composite of equivalences induces the composite of the isomorphisms of homologies. -/
@[simp]
theorem homologyEquiv_trans (hq : q ∘ₗ q = 0) :
    (E.trans E').homologyEquiv hd hq = (E.homologyEquiv hd he).trans (E'.homologyEquiv he hq) := by
  ext c
  simp

/-- The chain homotopy equivalence of an isomorphism of complexes `f` induces the isomorphism of
homologies `LinearEquiv.homologyEquiv` of `f`. -/
@[simp]
theorem homologyEquiv_ofLinearEquiv (f : M ≃ₗ[R] N)
    (hf : f.toLinearMap ∘ₗ d = e ∘ₗ f.toLinearMap) :
    (ofLinearEquiv f hf).homologyEquiv hd he = f.homologyEquiv hd he hf := by
  ext c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp

end Homology

/-- The composite of graded chain homotopy equivalences, with homotopies of the same degree `c`,
is graded. -/
theorem IsGraded.trans {ι : Type*} [AddMonoid ι] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
    {𝒞 : ι → Submodule R P} {c : ι} (h : E.IsGraded 𝒜 ℬ c) (h' : E'.IsGraded ℬ 𝒞 c) :
    (E.trans E').IsGraded 𝒜 𝒞 c where
  hom := by simpa using h'.hom.comp h.hom
  inv := by simpa using h.inv.comp h'.inv
  homotopyHomInvId := by
    rw [trans_homotopyHomInvId]
    exact h.homotopyHomInvId.add (by simpa using h.inv.comp (h'.homotopyHomInvId.comp h.hom))
  homotopyInvHomId := by
    rw [trans_homotopyInvHomId]
    exact h'.homotopyInvHomId.add (by simpa using h'.hom.comp (h.homotopyInvHomId.comp h'.inv))

end LinearHomotopyEquiv

end Ring

section CommRing

variable [CommRing R] [Module R M] [Module R N]

namespace LinearHomotopyEquiv

variable {d : Module.End R M} {e : Module.End R N} (E : LinearHomotopyEquiv d e)
  (Q : Type*) [AddCommGroup Q] [Module R Q]

/-- Tensoring with `Q` preserves a chain homotopy `g ∘ f - 1 = d ∘ h + h ∘ d`. -/
private theorem rTensor_homotopy_comm {f : M →ₗ[R] N} {g : N →ₗ[R] M} {h : Module.End R M}
    (hfg : g ∘ₗ f - LinearMap.id = d ∘ₗ h + h ∘ₗ d) :
    g.rTensor Q ∘ₗ f.rTensor Q - LinearMap.id =
      d.rTensor Q ∘ₗ h.rTensor Q + h.rTensor Q ∘ₗ d.rTensor Q := by
  rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_add, ← hfg, LinearMap.rTensor_sub, LinearMap.rTensor_id]

/-- Tensoring a chain homotopy equivalence on the right with a module `Q`: the chain maps and the
homotopies of `E`, tensored with the identity of `Q`, form a chain homotopy equivalence from
`(M ⊗ Q, d ⊗ 1)` to `(N ⊗ Q, e ⊗ 1)`. -/
noncomputable def rTensor : LinearHomotopyEquiv (d.rTensor Q) (e.rTensor Q) where
  hom := E.hom.rTensor Q
  inv := E.inv.rTensor Q
  homotopyHomInvId := E.homotopyHomInvId.rTensor Q
  homotopyInvHomId := E.homotopyInvHomId.rTensor Q
  hom_comm := by rw [← LinearMap.rTensor_comp, E.hom_comm, LinearMap.rTensor_comp]
  inv_comm := by rw [← LinearMap.rTensor_comp, E.inv_comm, LinearMap.rTensor_comp]
  homotopyHomInvId_comm := rTensor_homotopy_comm Q E.homotopyHomInvId_comm
  homotopyInvHomId_comm := rTensor_homotopy_comm Q E.homotopyInvHomId_comm

@[simp]
theorem rTensor_hom : (E.rTensor Q).hom = E.hom.rTensor Q :=
  (rfl)

@[simp]
theorem rTensor_inv : (E.rTensor Q).inv = E.inv.rTensor Q :=
  (rfl)

@[simp]
theorem rTensor_homotopyHomInvId :
    (E.rTensor Q).homotopyHomInvId = E.homotopyHomInvId.rTensor Q :=
  (rfl)

@[simp]
theorem rTensor_homotopyInvHomId :
    (E.rTensor Q).homotopyInvHomId = E.homotopyInvHomId.rTensor Q :=
  (rfl)

/-- Tensoring a graded chain homotopy equivalence with an internally graded module `Q` gives a
graded chain homotopy equivalence for the total gradings of the tensor products. -/
theorem IsGraded.rTensor {E : LinearHomotopyEquiv d e} {Q : Type*} [AddCommGroup Q] [Module R Q]
    {ι : Type*} [DecidableEq ι] [AddCommMonoid ι] {G : InternalGrading R M ι}
    {G' : InternalGrading R N ι} {c : ι} (h : E.IsGraded G.piece G'.piece c)
    (H : InternalGrading R Q ι) :
    (E.rTensor Q).IsGraded (G.tensorProduct H).piece (G'.tensorProduct H).piece c where
  hom := h.hom.rTensor H
  inv := h.inv.rTensor H
  homotopyHomInvId := h.homotopyHomInvId.rTensor H
  homotopyInvHomId := h.homotopyInvHomId.rTensor H

end LinearHomotopyEquiv

end CommRing

end TauCeti
