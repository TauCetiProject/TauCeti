/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Quotient.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.RingTheory.Idempotents.Module

import TauCeti.LinearAlgebra.Prod

/-!
# The homology of a square-zero linear endomorphism

A linear endomorphism `d` of a module `M` with `d ∘ d = 0` is a differential module, and its
homology is the kernel of `d` modulo its image. This file names that quotient concretely as
`d.homology hd = ker d ⧸ im d`, where `hd : d ∘ₗ d = 0`, and identifies it with Mathlib's
categorical homology of the
short complex `M ⟶ M ⟶ M` whose two maps are `d` (`LinearMap.homologyIso`).

The concrete quotient is what one needs to transport extra structure to homology that the category
of modules over the ring of `d` does not see, for instance an internal grading over a smaller
coefficient ring by which `d` is homogeneous: the elements of `d.homology hd` are classes of
elements of `M`, on which such structure is defined. The image is represented inside the kernel by
`boundariesInKer`.

## Main definitions

* `LinearMap.boundariesInKer`: the image of `d` as a submodule of the kernel of `d`.
* `LinearMap.homology`: for square-zero `d`, the kernel of `d` modulo its image.
* `LinearMap.homologyπ`: the class of an element of the kernel.
* `LinearMap.homologyEquivOfEqZero`: the homology of the zero endomorphism is the whole module.
* `LinearMap.homologyEquivOfExact`: the isomorphism from the homology to `N` induced by a linear
  map `φ : M → N` whose zeros among the cycles are exactly the boundaries and which is onto from
  the cycles.
* `LinearMap.finrank_homology_add_two_mul_finrank_range`: over a division ring, the homology of a
  square-zero endomorphism of a finite-dimensional space has dimension `dim V - 2 dim (im d)`.
* `LinearMap.finrank_homology_add_two_mul_finrank_range_of_conj`: the same count when `d` is
  conjugate to `f ∘ g ∘ h` with `f` injective and `h` surjective, with `dim (im g)` for
  `dim (im d)`.
* `LinearMap.homologyIso`: for `d ∘ d = 0`, Mathlib's homology of the short complex with both maps
  `d` is `d.homology hd`.
* `LinearMap.homologyMap`: the map on homology induced by a semilinear chain map
  `f` across coefficient rings with `f ∘ d = e ∘ f`.
* `LinearMap.homologyMap_bijective_of_bijective`: a bijective chain map induces a bijection on
  homology.
* `LinearMap.homologyEquivOfHomotopy`: the isomorphism of homologies induced by a chain homotopy
  equivalence.
* `LinearEquiv.homologyEquiv`: the equivalence of homologies induced by a semilinear equivalence `f`
  with `f ∘ d = e ∘ f`.
* `LinearMap.homologyPiEquiv`: the homology of a product of square-zero endomorphisms, over an
  arbitrary index type, is the product of their homologies.
* `LinearMap.homologyRTensorEquiv`: for a flat module `N`, the homology of `d ⊗ 1` on `M ⊗ N` is
  the homology of `d` tensored with `N`.
* `LinearEquiv.conjHomologyEquiv`: the equivalence from the homology of `d` to that of its
  conjugate `f ∘ d ∘ f⁻¹` by a semilinear equivalence `f`.
* `LinearMap.mappingCone`: the mapping cone `(m, n) ↦ (-d m, f m + e n)` of a linear chain map
  over a single coefficient ring.
* `LinearMap.sumMappingCone`: the mapping cone of a map between free modules `ι →₀ S` and
  `κ →₀ S`, as an endomorphism of the free module `(ι ⊕ κ) →₀ S`.

## Main results

* `LinearMap.mem_boundariesInKer`: an element of the kernel is a boundary exactly when it lies in
  the image of `d`.
* `LinearMap.exact_subtype_boundariesInKer_homologyπ`: the inclusion of the boundaries and
  `LinearMap.homologyπ` are exact: a cycle has zero class exactly when it is a boundary.
* `LinearMap.range_moduleCatToCycles_eq_boundariesInKer`: for `d ∘ d = 0`, the boundaries used by
  Mathlib's explicit homology of a short complex of modules are `d.boundariesInKer`.
* `LinearMap.homologyMap_surjective_iff` and `LinearMap.homologyMap_injective_iff`: elementwise
  descriptions of surjectivity and injectivity of the map induced on homology.
* `LinearMap.homologyMap_eq_of_sub_eq`: chain maps differing by `e ∘ h + h ∘ d` induce the same
  map on homology.
* `LinearMap.sub_eq_of_mappingCone_diagonal_homotopy`: component homotopies give a signed
  diagonal homotopy between maps of mapping cones.
* `LinearMap.homologyMap_mappingCone_eq_of_diagonal_homotopy`: diagonally homotopic chain
  maps induce equal maps on cone homology.
* `LinearMap.isInternal_range_homologyMap`: orthogonal idempotent chain maps adding up to the
  identity split the homology into the internal direct sum of the images of the induced maps.
* `LinearMap.mem_range_homologyMap_iff_exists`: the image of the map induced by an idempotent chain
  map consists of the classes of the cycles it fixes.
* `LinearMap.comp_comp_sub_id_eq_of_sub_id_eq`: a chain homotopy for a composite of two chain
  homotopy equivalences.
* `LinearMap.coprod_comp_mappingCone`: `(m, n) ↦ h m + g n` is a chain map out of the mapping
  cone of `f` when `g` is a chain map and `h` is a null-homotopy of `g ∘ f`.
* `LinearMap.ker_le_range_mappingCone_iff`: a linear chain map over a single coefficient ring
  induces a bijection on homology exactly when its mapping cone is exact.
* `LinearMap.ker_le_range_mappingCone_iff_forall_exists`: the mapping cone of `f` is exact
  exactly when every relative cycle of `f` is a relative boundary.
* `LinearMap.ker_le_range_sumMappingCone_iff`: the kernel of the mapping cone on `(ι ⊕ κ) →₀ S` lies
  in its range exactly when the same holds for the mapping cone on `(ι →₀ S) × (κ →₀ S)`.
* `HomologicalComplex.quasiIso_iff_bijective_homologyMap`: a morphism of complexes of modules of
  shape `ComplexShape.refl Unit`, that is, of modules with a square-zero endomorphism, is a
  quasi-isomorphism exactly when it induces a bijection on `ker d ⧸ im d`.
* `HomologicalComplex.moduleCatHomologyIso`: the categorical homology of a one-object complex is
  the concrete homology of its differential, preserving its selected module structures.
-/

public section

open CategoryTheory

namespace LinearMap

section Semiring

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] (d : M →ₗ[S] M)

/-- The intersection of the image and kernel of a linear endomorphism `d`, viewed as a submodule
of the kernel. For a square-zero endomorphism, this is its full image. -/
abbrev boundariesInKer : Submodule S (ker d) :=
  (range d).comap (ker d).subtype

/-- An element of the kernel of `d` is a boundary exactly when it is a value of `d`. -/
theorem mem_boundariesInKer {z : ker d} : z ∈ d.boundariesInKer ↔ (z : M) ∈ range d :=
  Iff.rfl

end Semiring

/-- A homotopy from `v` to zero modulo `N` makes `v` commute with `d` modulo `N`. -/
theorem commutator_mem_of_homotopy {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    {d h v : M →ₗ[S] M} (hd : d ∘ₗ d = 0) {N : Submodule S M} (hN : N ≤ N.comap d)
    (hhom : ∀ m, d (h m) + h (d m) - v m ∈ N) (u : M) : v (d u) - d (v u) ∈ N := by
  have hdd (m : M) : d (d m) = 0 := congr($hd m)
  have h := N.sub_mem (hN (hhom u)) (hhom (d u))
  simp only [map_sub, map_add, hdd, map_zero, zero_add, add_zero] at h
  simpa only [sub_sub_sub_cancel_left] using h

section Ring

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] (d : M →ₗ[S] M)

/-- The homology `ker d ⧸ im d` of a square-zero linear endomorphism `d`. -/
abbrev homology (_hd : d ∘ₗ d = 0) : Type _ :=
  ker d ⧸ d.boundariesInKer

/-- The class in the homology of `d` of an element of the kernel of `d`. -/
noncomputable def homologyπ (hd : d ∘ₗ d = 0) : ker d →ₗ[S] d.homology hd :=
  d.boundariesInKer.mkQ

/-- The class of an element of the kernel is its class modulo the boundaries. -/
@[simp]
theorem homologyπ_apply (hd : d ∘ₗ d = 0) (z : ker d) :
    d.homologyπ hd z = Submodule.Quotient.mk z :=
  (rfl)

/-- Every homology class is the class of an element of the kernel. -/
theorem homologyπ_surjective (hd : d ∘ₗ d = 0) : Function.Surjective (d.homologyπ hd) :=
  Submodule.mkQ_surjective _

/-- An element of the kernel has zero class exactly when it is a value of `d`. -/
theorem homologyπ_eq_zero_iff (hd : d ∘ₗ d = 0) (z : ker d) :
    d.homologyπ hd z = 0 ↔ (z : M) ∈ range d :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cycles have the same class exactly when they differ by a value of `d`. -/
theorem homologyπ_eq_homologyπ_iff (hd : d ∘ₗ d = 0) {z z' : M} (hz : z ∈ ker d)
    (hz' : z' ∈ ker d) :
    d.homologyπ hd ⟨z, hz⟩ = d.homologyπ hd ⟨z', hz'⟩ ↔ z - z' ∈ range d := by
  rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff, Submodule.coe_sub]

/-- The boundaries, as a submodule of the cycles, and the class map `LinearMap.homologyπ` form an
exact sequence: a cycle has zero class exactly when it is a boundary. -/
theorem exact_subtype_boundariesInKer_homologyπ (hd : d ∘ₗ d = 0) :
    Function.Exact d.boundariesInKer.subtype (d.homologyπ hd) :=
  exact_subtype_mkQ d.boundariesInKer

/-- A scalar multiple of the class of a cycle is the class of the scalar multiple of the cycle. -/
theorem smul_homologyπ (hd : d ∘ₗ d = 0) (s : S) {z : M} (hz : z ∈ ker d) :
    s • d.homologyπ hd ⟨z, hz⟩ = d.homologyπ hd ⟨s • z, Submodule.smul_mem _ s hz⟩ := by
  rw [← map_smul, SetLike.mk_smul_mk]

/-- The homology of a zero endomorphism is the whole module: every element is a cycle and only
`0` is a boundary. -/
noncomputable def homologyEquivOfEqZero (hd : d ∘ₗ d = 0) (h : d = 0) : d.homology hd ≃ₗ[S] M :=
  (Submodule.quotEquivOfEqBot _ (by ext z; simp [h])).trans (LinearEquiv.ofTop _ (by simp [h]))

/-- `homologyEquivOfEqZero` sends the class of a cycle to the cycle itself. -/
@[simp]
theorem homologyEquivOfEqZero_mk (hd : d ∘ₗ d = 0) (h : d = 0) (z : ker d) :
    d.homologyEquivOfEqZero hd h (Submodule.Quotient.mk z) = z := by
  simp [homologyEquivOfEqZero, Submodule.quotEquivOfEqBot_apply_mk, LinearEquiv.ofTop_apply]

/-- The boundaries of `d` are the cycles killed by `φ`, when `φ` kills the boundaries and every
cycle killed by `φ` is a boundary. -/
private theorem boundariesInKer_eq_ker_comp_subtype {N : Type*} [AddCommGroup N] [Module S N]
    (φ : M →ₗ[S] N) (hφd : ∀ m, φ (d m) = 0) (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z) :
    d.boundariesInKer = ker (φ ∘ₗ (ker d).subtype) := by
  ext z
  rw [mem_boundariesInKer, mem_ker, comp_apply, Submodule.subtype_apply]
  exact ⟨fun ⟨m, hm⟩ => hm ▸ hφd m, fun h => hexact z (mem_ker.mp z.property) h⟩

/-- **The homology computed by a class map.** A linear map `φ : M → N` that kills the boundaries
of a square-zero endomorphism `d`, whose zeros among the cycles are exactly the boundaries, and
which is onto from the cycles, induces an isomorphism from the homology of `d` to `N`. The
hypotheses are stated elementwise, so that they can be checked on a concrete complex without
naming its submodules of cycles and boundaries. -/
noncomputable def homologyEquivOfExact (hd : d ∘ₗ d = 0) {N : Type*} [AddCommGroup N]
    [Module S N] (φ : M →ₗ[S] N) (hφd : ∀ m, φ (d m) = 0)
    (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z) (hsurj : ∀ n, ∃ z, d z = 0 ∧ φ z = n) :
    d.homology hd ≃ₗ[S] N :=
  (Submodule.quotEquivOfEq _ _ (boundariesInKer_eq_ker_comp_subtype d φ hφd hexact)).trans
    ((φ ∘ₗ (ker d).subtype).quotKerEquivOfSurjective fun n => by
      obtain ⟨z, hz, rfl⟩ := hsurj n
      exact ⟨⟨z, hz⟩, rfl⟩)

/-- `homologyEquivOfExact` sends the class of a cycle `z` to `φ z`. -/
@[simp]
theorem homologyEquivOfExact_mk (hd : d ∘ₗ d = 0) {N : Type*} [AddCommGroup N] [Module S N]
    (φ : M →ₗ[S] N) (hφd : ∀ m, φ (d m) = 0) (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z)
    (hsurj : ∀ n, ∃ z, d z = 0 ∧ φ z = n) (z : ker d) :
    d.homologyEquivOfExact hd φ hφd hexact hsurj (Submodule.Quotient.mk z) = φ z := by
  rw [homologyEquivOfExact, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z

/-- **The rank of the homology of a square-zero endomorphism.** Over a division ring, a square-zero
endomorphism `d` of a finite-dimensional space `V` has homology of dimension
`dim V - 2 dim (im d)`: its kernel has dimension `dim V - dim (im d)` and contains its image. -/
theorem finrank_homology_add_two_mul_finrank_range {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : V →ₗ[K] V) (hd : d ∘ₗ d = 0) :
    Module.finrank K (d.homology hd) + 2 * Module.finrank K (range d) = Module.finrank K V := by
  have h₁ : Module.finrank K (d.homology hd) + Module.finrank K d.boundariesInKer =
      Module.finrank K (ker d) :=
    Submodule.finrank_quotient_add_finrank _
  have h₂ : Module.finrank K d.boundariesInKer = Module.finrank K (range d) :=
    (Submodule.comapSubtypeEquivOfLe (range_le_ker_iff.mpr hd)).finrank_eq
  have h₃ := d.finrank_range_add_finrank_ker
  omega

/-- **The rank of the homology of a conjugate of a factored map.** Over a division ring, if a
square-zero endomorphism `d` of `M`, transported along `e : M ≃ N` to a finite-dimensional space,
is `f ∘ g ∘ h` with `f` injective and `h` surjective, then its homology has dimension
`dim N - 2 dim (im g)`. -/
theorem finrank_homology_add_two_mul_finrank_range_of_conj {K M N P Q : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] (d : M →ₗ[K] M)
    (hd : d ∘ₗ d = 0) (e : M ≃ₗ[K] N) (g : P →ₗ[K] Q) {f : Q →ₗ[K] N} {h : N →ₗ[K] P}
    (hf : Function.Injective f) (hh : Function.Surjective h)
    (hconj : (e : M →ₗ[K] N) ∘ₗ d ∘ₗ (e.symm : N →ₗ[K] M) = f ∘ₗ g ∘ₗ h) :
    Module.finrank K (d.homology hd) + 2 * Module.finrank K (range g) = Module.finrank K N := by
  have : FiniteDimensional K M := e.symm.finiteDimensional
  rw [← finrank_range_eq_of_conj e d g hf hh hconj, finrank_homology_add_two_mul_finrank_range,
    e.finrank_eq]

/-- The short complex `M ⟶ M ⟶ M` of `S`-modules whose two maps are a square-zero endomorphism
`d`. -/
abbrev shortComplex (hd : d ∘ₗ d = 0) : ShortComplex (ModuleCat S) :=
  ShortComplex.mk (ModuleCat.ofHom d) (ModuleCat.ofHom d) (by
    rw [← ModuleCat.ofHom_comp, hd, ModuleCat.ofHom_zero])

/-- For a square-zero endomorphism `d`, the boundaries of Mathlib's explicit homology of the short
complex `M ⟶ M ⟶ M` with both maps `d` are the image of `d` inside its kernel. -/
theorem range_moduleCatToCycles_eq_boundariesInKer (hd : d ∘ₗ d = 0) :
    range (d.shortComplex hd).moduleCatToCycles = d.boundariesInKer := by
  ext z
  rw [mem_boundariesInKer, mem_range, mem_range]
  exact exists_congr fun _ ↦ Subtype.ext_iff

/-- For a square-zero endomorphism `d`, Mathlib's homology of the short complex `M ⟶ M ⟶ M` with
both maps `d` is the concrete homology `ker d ⧸ im d`. -/
noncomputable def homologyIso (hd : d ∘ₗ d = 0) :
    (d.shortComplex hd).homology ≅ ModuleCat.of S (d.homology hd) :=
  (d.shortComplex hd).moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ (d.range_moduleCatToCycles_eq_boundariesInKer hd)).toModuleIso

/-- The inverse comparison sends the quotient class of a cycle to its categorical class. -/
theorem homologyIso_inv_homologyπ (hd : d ∘ₗ d = 0) (z : ker d) :
    (d.homologyIso hd).inv (d.homologyπ hd z) =
      (d.shortComplex hd).homologyπ ((d.shortComplex hd).moduleCatCyclesIso.inv z) := by
  let e := Submodule.quotEquivOfEq _ _
    (d.range_moduleCatToCycles_eq_boundariesInKer hd)
  have he : e.symm (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := by
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply, e, Submodule.quotEquivOfEq_mk]
  -- Separate the inverse categorical homology comparison from the boundary-submodule change.
  change (d.shortComplex hd).moduleCatHomologyIso.inv
      (e.toModuleIso.inv (Submodule.Quotient.mk z)) = _
  rw [LinearEquiv.toModuleIso_inv]
  -- Normalize the bundled module-map application to the quotient equivalence's own carrier.
  change (d.shortComplex hd).moduleCatHomologyIso.inv
      (e.symm (Submodule.Quotient.mk z)) = _
  rw [he]
  exact (congrArg (fun f => f z) (d.shortComplex hd).moduleCatCyclesIso_inv_π).symm

section SemilinearMap

variable {T N : Type*} [Ring T] [AddCommGroup N] [Module T N]
  {σ : S →+* T} {d} {e : N →ₗ[T] N}

/-- The map on homology induced by a chain map `f` from `(M, d)` to `(N, e)`, that is, a semilinear
map with `f ∘ d = e ∘ f`: the class of a cycle `z` goes to the class of `f z`. -/
noncomputable def homologyMap (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) : d.homology hd →ₛₗ[σ] e.homology he :=
  d.boundariesInKer.mapQ e.boundariesInKer
    (f.restrict fun _ ↦ map_mem_ker_of_comp_eq (d := d) (e := e) f hf) <| by
    rintro z ⟨w, hw⟩
    refine ⟨f w, ?_⟩
    rw [Submodule.subtype_apply, coe_restrict_apply, ← comp_apply e f, ← hf, comp_apply, hw,
      Submodule.subtype_apply]

/-- The induced map on homology sends the class of a cycle `z` to the class of `f z`. -/
@[simp]
theorem homologyMap_mk (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) (z : ker d) :
    homologyMap f hd he hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf z.property⟩ :=
  (rfl)

/-- The induced map on homology sends the class of a cycle `z` to the class of `f z`, stated on
`LinearMap.homologyπ`. -/
theorem homologyMap_homologyπ (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) {z : M} (hz : z ∈ ker d) :
    homologyMap f hd he hf (d.homologyπ hd ⟨z, hz⟩) =
      e.homologyπ he ⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf hz⟩ :=
  (rfl)

/-- **Homotopic chain maps induce the same map on homology.** If `f - g = e ∘ h + h ∘ d` for some
linear map `h`, a chain homotopy from `g` to `f`, then `f` and `g` induce the same map on
homology. -/
theorem homologyMap_eq_of_sub_eq (f g h : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hg : g ∘ₛₗ d = e ∘ₛₗ g) (hfg : f - g = e ∘ₛₗ h + h ∘ₛₗ d) :
    homologyMap f hd he hf = homologyMap g hd he hg := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [homologyMap_mk, homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer]
  refine ⟨h z, ?_⟩
  simpa [mem_ker.mp z.property] using congr($hfg z).symm

/-- The map induced by `f` on homology is surjective exactly when every cycle of `e` differs from
the image of a cycle of `d` by a boundary. -/
theorem homologyMap_surjective_iff (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) :
    Function.Surjective (homologyMap f hd he hf) ↔
      ∀ n ∈ ker e, ∃ m ∈ ker d, n - f m ∈ range e := by
  refine ⟨fun h n hn ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (e.homologyπ he ⟨n, hn⟩)
    obtain ⟨m, rfl⟩ := d.homologyπ_surjective hd c
    simp only [homologyπ_apply, homologyMap_mk, Submodule.Quotient.eq'] at hc
    exact ⟨m, m.property, by simpa [neg_add_eq_sub] using hc⟩
  · obtain ⟨n, rfl⟩ := e.homologyπ_surjective he c
    obtain ⟨m, hm, hnm⟩ := h n n.property
    refine ⟨d.homologyπ hd ⟨m, hm⟩, ?_⟩
    simpa [Submodule.Quotient.eq', neg_add_eq_sub] using hnm

/-- The map induced by `f` on homology is injective exactly when every cycle of `d` whose image
under `f` is a boundary is itself a boundary. -/
theorem homologyMap_injective_iff (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) :
    Function.Injective (homologyMap f hd he hf) ↔
      ∀ m ∈ ker d, f m ∈ range e → m ∈ range d := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h m hm hfm ↦ ?_, fun h c hc ↦ ?_⟩
  · simpa [Submodule.Quotient.mk_eq_zero] using h (d.homologyπ hd ⟨m, hm⟩) <| by
      simpa [Submodule.Quotient.mk_eq_zero] using hfm
  · obtain ⟨m, rfl⟩ := d.homologyπ_surjective hd c
    simp only [mem_ker, homologyπ_apply, homologyMap_mk, Submodule.Quotient.mk_eq_zero] at hc ⊢
    exact h m m.property hc

/-- **A bijective chain map induces a bijection on homology.** -/
theorem homologyMap_bijective_of_bijective (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hb : Function.Bijective f) :
    Function.Bijective (homologyMap f hd he hf) := by
  have hfd (m : M) : f (d m) = e (f m) := congr($hf m)
  refine ⟨(homologyMap_injective_iff f hd he hf).mpr fun m _ ⟨n, hn⟩ ↦ ?_,
    (homologyMap_surjective_iff f hd he hf).mpr fun n hn ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := hb.2 n
    exact ⟨n, hb.1 (by rw [hfd, hn])⟩
  · obtain ⟨m, rfl⟩ := hb.2 n
    exact ⟨m, hb.1 (by rw [hfd, mem_ker.mp hn, map_zero]), by simp⟩

/-- Between zero endomorphisms, the map induced on homology is `f` itself, transported along the
identifications `LinearMap.homologyEquivOfEqZero` of the homology with the module. -/
theorem homologyEquivOfEqZero_homologyMap (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hd0 : d = 0) (he0 : e = 0) (c : d.homology hd) :
    e.homologyEquivOfEqZero he he0 (homologyMap f hd he hf c) =
      f (d.homologyEquivOfEqZero hd hd0 c) :=
  Submodule.Quotient.induction_on _ c fun z ↦ by
    rw [homologyMap_mk, homologyEquivOfEqZero_mk, homologyEquivOfEqZero_mk]

/-- Between zero endomorphisms, the map induced by `f` on homology is bijective exactly when `f`
is. -/
theorem homologyMap_bijective_iff_of_eq_zero (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hd0 : d = 0) (he0 : e = 0) :
    Function.Bijective (homologyMap f hd he hf) ↔ Function.Bijective f := by
  set eM := d.homologyEquivOfEqZero hd hd0
  set eN := e.homologyEquivOfEqZero he he0
  have h : ⇑(homologyMap f hd he hf) = eN.symm ∘ f ∘ eM := funext fun c ↦ by
    rw [Function.comp_apply, Function.comp_apply,
      ← homologyEquivOfEqZero_homologyMap f hd he hf hd0 he0, LinearEquiv.symm_apply_apply]
  rw [h, ← LinearEquiv.coe_toEquiv, ← LinearEquiv.coe_toEquiv eM, Equiv.comp_bijective,
    Equiv.bijective_comp]

variable (d) in
/-- The identity chain map induces the identity map on homology. -/
@[simp]
theorem homologyMap_id (hd : d ∘ₗ d = 0) :
    homologyMap LinearMap.id hd hd (by simp) = LinearMap.id := by
  ext z
  simp

variable (d e) in
/-- The zero chain map induces the zero map on homology. -/
@[simp]
theorem homologyMap_zero (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    homologyMap (0 : M →ₛₗ[σ] N) hd he (by simp) = 0 := by
  ext z
  simp

/-- The map on homology induced by `-f` is the negative of the map induced by `f`. -/
@[simp]
theorem homologyMap_neg (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) :
    homologyMap (-f) hd he (by rw [neg_comp, comp_neg, hf]) = -homologyMap f hd he hf := by
  ext z
  simp [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]

/-- The map on homology induced by `f + g` is the sum of the maps induced by `f` and `g`. -/
@[simp]
theorem homologyMap_add (f g : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hg : g ∘ₛₗ d = e ∘ₛₗ g) :
    homologyMap (f + g) hd he (by rw [add_comp, comp_add, hf, hg]) =
      homologyMap f hd he hf + homologyMap g hd he hg := by
  ext z
  simp [← Submodule.Quotient.mk_add]

/-- The map on homology induced by `f - g` is the difference of the maps induced by `f` and
`g`. -/
@[simp]
theorem homologyMap_sub (f g : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₛₗ d = e ∘ₛₗ f) (hg : g ∘ₛₗ d = e ∘ₛₗ g) :
    homologyMap (f - g) hd he (by rw [sub_comp, comp_sub, hf, hg]) =
      homologyMap f hd he hf - homologyMap g hd he hg := by
  ext z
  simp [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]

variable {U P : Type*} [Ring U] [AddCommGroup P] [Module U P] {q : P →ₗ[U] P}
  {τ : T →+* U} {υ : S →+* U} [RingHomCompTriple σ τ υ]

/-- The map on homology induced by a composite is the composite of the induced maps. -/
theorem homologyMap_comp (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f)
    (hg : g ∘ₛₗ e = q ∘ₛₗ g) :
    homologyMap (g ∘ₛₗ f : M →ₛₗ[υ] P) hd hq
        (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) =
      (homologyMap g he hq hg ∘ₛₗ homologyMap f hd he hf :
        d.homology hd →ₛₗ[υ] q.homology hq) := by
  ext z
  simp

/-- The composite of two induced maps on homology is the map induced by the composite. This is
`homologyMap_comp` read right to left, the orientation usable by `simp`: its left-hand side
mentions the intermediate differential `e`, which the left-hand side of `homologyMap_comp` does
not. -/
@[simp]
theorem homologyMap_comp_homologyMap (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f)
    (hg : g ∘ₛₗ e = q ∘ₛₗ g) :
    (homologyMap g he hq hg ∘ₛₗ homologyMap f hd he hf :
        d.homology hd →ₛₗ[υ] q.homology hq) =
      homologyMap (g ∘ₛₗ f : M →ₛₗ[υ] P) hd hq
        (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) :=
  (homologyMap_comp g f hd he hq hf hg).symm

/-- Applying two induced maps on homology in turn is applying the map induced by the composite.
The scalar homomorphism of the composite is selected by `RingHomCompTriple`, as for the bundled
composition in `homologyMap_comp_homologyMap`. -/
@[simp]
theorem homologyMap_homologyMap (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₛₗ d = e ∘ₛₗ f)
    (hg : g ∘ₛₗ e = q ∘ₛₗ g) (c : d.homology hd) :
    homologyMap g he hq hg (homologyMap f hd he hf c) =
      homologyMap (g ∘ₛₗ f : M →ₛₗ[υ] P) hd hq
        (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) c :=
  congr($(homologyMap_comp_homologyMap g f hd he hq hf hg) c)

/-- If chain maps satisfy `g ∘ f = k`, then so do the maps they induce on homology. -/
theorem homologyMap_homologyMap_of_comp_eq {g : N →ₛₗ[τ] P} {f : M →ₛₗ[σ] N}
    {k : M →ₛₗ[υ] P} {hd : d ∘ₗ d = 0} {he : e ∘ₗ e = 0} {hq : q ∘ₗ q = 0}
    {hf : f ∘ₛₗ d = e ∘ₛₗ f} {hg : g ∘ₛₗ e = q ∘ₛₗ g} {hk : k ∘ₛₗ d = q ∘ₛₗ k}
    (hgf : g ∘ₛₗ f = k) (c : d.homology hd) :
    homologyMap g he hq hg (homologyMap f hd he hf c) = homologyMap k hd hq hk c := by
  subst hgf
  exact homologyMap_homologyMap g f hd he hq hf hg c

/-- If chain maps satisfy `g ∘ f = 0`, then so do the maps they induce on homology. -/
theorem homologyMap_homologyMap_of_comp_eq_zero {g : N →ₛₗ[τ] P} {f : M →ₛₗ[σ] N}
    {hd : d ∘ₗ d = 0} {he : e ∘ₗ e = 0} {hq : q ∘ₗ q = 0} {hf : f ∘ₛₗ d = e ∘ₛₗ f}
    {hg : g ∘ₛₗ e = q ∘ₛₗ g} (hgf : g ∘ₛₗ f = 0) (c : d.homology hd) :
    homologyMap g he hq hg (homologyMap f hd he hf c) = 0 := by
  rw [homologyMap_homologyMap_of_comp_eq (hk := by simp) hgf, homologyMap_zero,
    LinearMap.zero_apply]

end SemilinearMap

section Idempotent

variable {d} {ι : Type*} {p : ι → M →ₗ[S] M} {hd : d ∘ₗ d = 0}
  {hp : ∀ i, p i ∘ₗ d = d ∘ₗ p i}

/-- A class lies in the image of the map induced by an idempotent chain map `p` exactly when it
is the class of a cycle fixed by `p`. -/
theorem mem_range_homologyMap_iff_exists {p : M →ₗ[S] M} {hp : p ∘ₗ d = d ∘ₗ p}
    (hpp : p ∘ₗ p = p) {c : d.homology hd} :
    c ∈ range (homologyMap p hd hd hp) ↔ ∃ z : ker d, p z = z ∧ d.homologyπ hd z = c := by
  refine ⟨?_, fun ⟨z, hz, hzc⟩ => ⟨c, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨z, rfl⟩ := d.homologyπ_surjective hd c
    exact ⟨⟨p z, map_mem_ker_of_comp_eq p hp z.property⟩, congr($hpp z), rfl⟩
  · rw [← hzc, homologyπ_apply, homologyMap_mk]
    exact congrArg _ (Subtype.ext hz)

/-- The maps induced on homology by chain maps `p i` adding up to the identity over `s` add up to
the identity. -/
theorem sum_homologyMap_apply_of_sum_eq_id (s : Finset ι)
    (hsum : ∑ i ∈ s, p i = LinearMap.id) (c : d.homology hd) :
    ∑ i ∈ s, homologyMap (p i) hd hd (hp i) c = c := by
  obtain ⟨z, rfl⟩ := d.homologyπ_surjective hd c
  simp_rw [homologyπ_apply, homologyMap_mk, ← Submodule.mkQ_apply, ← map_sum]
  exact congrArg _ (Subtype.ext (by simpa using congr($hsum z)))

/-- **Orthogonal idempotent chain maps adding up to the identity split the homology.** If the
chain maps `p i` satisfy `p i ∘ p j = 0` for `i ≠ j`, and the `p i` over a finite set `s` add up
to the identity (so that each `p i` is idempotent), then the homology is the internal direct sum
of the images of the maps induced by the `p i`. -/
theorem isInternal_range_homologyMap [DecidableEq ι] (s : Finset ι)
    (hpq : ∀ i j, i ≠ j → p i ∘ₗ p j = 0)
    (hsum : ∑ i ∈ s, p i = LinearMap.id) :
    DirectSum.IsInternal fun i => range (homologyMap (p i) hd hd (hp i)) :=
  TauCeti.isInternal_range_of_sum_eq s
    (fun i j hij => homologyMap_homologyMap_of_comp_eq_zero (hpq i j hij))
    (sum_homologyMap_apply_of_sum_eq_id s hsum)

end Idempotent

section Homotopy

variable {N P : Type*} [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] {d}
  {e : N →ₗ[S] N}

/-- **Composites of chain homotopy equivalences.** If `g ∘ f - 1 = d ∘ h + h ∘ d` and
`g' ∘ f' - 1 = e ∘ k + k ∘ e` for chain maps `f` and `g`, then
`(g ∘ g') ∘ (f' ∘ f) - 1 = d ∘ l + l ∘ d` for `l = h + g ∘ k ∘ f`. Neither `d` nor `e` needs to
square to zero. -/
theorem comp_comp_sub_id_eq_of_sub_id_eq {f : M →ₗ[S] N} {g : N →ₗ[S] M} {f' : N →ₗ[S] P}
    {g' : P →ₗ[S] N} {h : M →ₗ[S] M} {k : N →ₗ[S] N} (hf : f ∘ₗ d = e ∘ₗ f)
    (hg : g ∘ₗ e = d ∘ₗ g) (hgf : g ∘ₗ f - LinearMap.id = d ∘ₗ h + h ∘ₗ d)
    (hgf' : g' ∘ₗ f' - LinearMap.id = e ∘ₗ k + k ∘ₗ e) :
    (g ∘ₗ g') ∘ₗ (f' ∘ₗ f) - LinearMap.id =
      d ∘ₗ (h + g ∘ₗ k ∘ₗ f) + (h + g ∘ₗ k ∘ₗ f) ∘ₗ d := by
  ext x
  have h₃ (y : N) : g (e y) = d (g y) := congr($hg y)
  have h₄ : e (f x) = f (d x) := congr($hf x).symm
  have h₁ : g (g' (f' (f x))) - g (f x) = d (g (k (f x))) + g (k (f (d x))) := by
    simpa [h₃, h₄] using congr(g ($hgf' (f x)))
  have h₂ : g (f x) - x = d (h x) + h (d x) := by simpa using congr($hgf x)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_add]
  rw [← sub_add_sub_cancel _ (g (f x)), h₁, h₂]
  abel

/-- **A chain homotopy equivalence induces an isomorphism on homology.** If chain maps
`f : (M, d) → (N, e)` and `g : (N, e) → (M, d)` between square-zero endomorphisms have
`g ∘ f - 1 = d ∘ h + h ∘ d` and `f ∘ g - 1 = e ∘ k + k ∘ e` for some `h` and `k`, the maps they
induce on homology are mutually inverse. -/
noncomputable def homologyEquivOfHomotopy (f : M →ₗ[S] N) (g : N →ₗ[S] M) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (hgf : ∃ h : M →ₗ[S] M, g ∘ₗ f - LinearMap.id = d ∘ₗ h + h ∘ₗ d)
    (hfg : ∃ k : N →ₗ[S] N, f ∘ₗ g - LinearMap.id = e ∘ₗ k + k ∘ₗ e) :
    d.homology hd ≃ₗ[S] e.homology he :=
  LinearEquiv.ofLinearMap (homologyMap f hd he hf) (homologyMap g he hd hg)
    (by
      obtain ⟨k, hk⟩ := hfg
      rw [homologyMap_comp_homologyMap, homologyMap_eq_of_sub_eq _ _ k he he _ (by simp) hk,
        homologyMap_id])
    (by
      obtain ⟨h, hh⟩ := hgf
      rw [homologyMap_comp_homologyMap, homologyMap_eq_of_sub_eq _ _ h hd hd _ (by simp) hh,
        homologyMap_id])

/-- The isomorphism induced by a chain homotopy equivalence is the map induced by `f`. -/
@[simp]
theorem homologyEquivOfHomotopy_apply (f : M →ₗ[S] N) (g : N →ₗ[S] M) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (hgf : ∃ h : M →ₗ[S] M, g ∘ₗ f - LinearMap.id = d ∘ₗ h + h ∘ₗ d)
    (hfg : ∃ k : N →ₗ[S] N, f ∘ₗ g - LinearMap.id = e ∘ₗ k + k ∘ₗ e) (c : d.homology hd) :
    homologyEquivOfHomotopy f g hd he hf hg hgf hfg c = homologyMap f hd he hf c :=
  (rfl)

/-- The inverse of the isomorphism induced by a chain homotopy equivalence is the map induced by
`g`. -/
@[simp]
theorem homologyEquivOfHomotopy_symm_apply (f : M →ₗ[S] N) (g : N →ₗ[S] M) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (hgf : ∃ h : M →ₗ[S] M, g ∘ₗ f - LinearMap.id = d ∘ₗ h + h ∘ₗ d)
    (hfg : ∃ k : N →ₗ[S] N, f ∘ₗ g - LinearMap.id = e ∘ₗ k + k ∘ₗ e) (c : e.homology he) :
    (homologyEquivOfHomotopy f g hd he hf hg hgf hfg).symm c = homologyMap g he hd hg c :=
  (rfl)

end Homotopy

section Product

variable {N : Type*} [AddCommGroup N] [Module S N] (e : N →ₗ[S] N)

/-- The product of two square-zero endomorphisms squares to zero. -/
theorem prodMap_comp_prodMap_eq_zero {d : M →ₗ[S] M} {e : N →ₗ[S] N} (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) : d.prodMap e ∘ₗ d.prodMap e = 0 := by
  rw [prodMap_comp, hd, he, prodMap_zero]

/-- Homology of a product differential is the product of the two homologies. -/
noncomputable def homologyProdEquiv (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    (d.prodMap e).homology (prodMap_comp_prodMap_eq_zero hd he) ≃ₗ[S]
      d.homology hd × e.homology he := by
  let E := kerProdMapEquiv d e
  refine (Submodule.Quotient.equiv (d.prodMap e).boundariesInKer
    (d.boundariesInKer.prod e.boundariesInKer) E ?_).trans
      (Submodule.quotientProdEquiv _ _)
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := (mem_boundariesInKer _).mp hw
    exact ⟨⟨v.1, by simpa [E] using congrArg Prod.fst hv⟩,
      ⟨v.2, by simpa [E] using congrArg Prod.snd hv⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    exact ⟨(u, v), Prod.ext (by simpa [E] using hu) (by simpa [E] using hv)⟩

/-- The product-homology equivalence sends a cycle class to its two component classes. -/
@[simp]
theorem homologyProdEquiv_mk (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (z : ker (d.prodMap e)) :
    d.homologyProdEquiv e hd he (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk ⟨z.val.1, congrArg Prod.fst (mem_ker.mp z.property)⟩,
        Submodule.Quotient.mk ⟨z.val.2, congrArg Prod.snd (mem_ker.mp z.property)⟩) := by
  simp only [homologyProdEquiv, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, Submodule.quotientProdEquiv_apply_mk, Prod.mk.injEq]
  exact ⟨congrArg _ (Subtype.ext (by simp)), congrArg _ (Subtype.ext (by simp))⟩

/-- The inverse product-homology equivalence sends two cycle classes to their product class. -/
@[simp]
theorem homologyProdEquiv_symm_mk (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (x : ker d) (y : ker e) :
    (d.homologyProdEquiv e hd he).symm (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨((x : M), (y : N)), mem_ker.mpr (Prod.ext (mem_ker.mp x.property) (mem_ker.mp y.property))⟩
            := by
  apply (d.homologyProdEquiv e hd he).injective
  simp only [LinearEquiv.apply_symm_apply, homologyProdEquiv_mk]

section Pi

variable {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module S (N i)]
  (f : ∀ i, N i →ₗ[S] N i)

/-- The component at `i` of a cycle of the product differential, as a cycle of `f i`. -/
private noncomputable def kerPiMapProj (i : ι) : ker (piMap f) →ₗ[S] ker (f i) :=
  ((proj i).comp (ker (piMap f)).subtype).codRestrict (ker (f i)) fun z =>
    congr_fun (mem_ker.mp z.property) i

/-- The family of the classes of the components of a cycle of the product differential. -/
private noncomputable def homologyPiMap (hf : ∀ i, f i ∘ₗ f i = 0) :
    ker (piMap f) →ₗ[S] ∀ i, (f i).homology (hf i) :=
  LinearMap.pi fun i => (f i).homologyπ (hf i) ∘ₗ kerPiMapProj f i

private theorem homologyPiMap_apply (hf : ∀ i, f i ∘ₗ f i = 0) (z : ker (piMap f)) (i : ι) :
    homologyPiMap f hf z i =
      Submodule.Quotient.mk ⟨z.val i, congr_fun (mem_ker.mp z.property) i⟩ :=
  (rfl)

/-- Every family of homology classes is the family of the classes of the components of a cycle of
the product differential. -/
private theorem homologyPiMap_surjective (hf : ∀ i, f i ∘ₗ f i = 0) :
    Function.Surjective (homologyPiMap f hf) := fun y => by
  choose z hz using fun i => (f i).homologyπ_surjective (hf i) (y i)
  refine ⟨⟨fun i => z i, mem_ker.mpr (funext fun i => mem_ker.mp (z i).property)⟩,
    funext fun i => ?_⟩
  rw [homologyPiMap_apply, ← hz i, homologyπ_apply]

/-- A cycle of the product differential is a boundary exactly when each of its components is. -/
private theorem ker_homologyPiMap (hf : ∀ i, f i ∘ₗ f i = 0) :
    (piMap f).boundariesInKer = ker (homologyPiMap f hf) := by
  ext z
  rw [mem_boundariesInKer, mem_ker, funext_iff]
  simp only [homologyPiMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
    mem_boundariesInKer, mem_range]
  constructor
  · rintro ⟨w, hw⟩ i
    exact ⟨w i, congr_fun hw i⟩
  · intro h
    choose w hw using h
    exact ⟨w, funext hw⟩

/-- **The homology of a product of square-zero endomorphisms is the product of their
homologies.** The class of a cycle of the product differential goes to the family of the classes
of its components (`LinearMap.homologyPiEquiv_mk`). The index type is arbitrary: the product is
not assumed finite. -/
noncomputable def homologyPiEquiv (hf : ∀ i, f i ∘ₗ f i = 0) :
    (piMap f).homology (piMap_comp_piMap_eq_zero hf) ≃ₗ[S] ∀ i, (f i).homology (hf i) :=
  (Submodule.quotEquivOfEq _ _ (ker_homologyPiMap f hf)).trans
    ((homologyPiMap f hf).quotKerEquivOfSurjective (homologyPiMap_surjective f hf))

/-- The product-homology equivalence sends the class of a cycle to the family of the classes of its
components. -/
@[simp]
theorem homologyPiEquiv_mk (hf : ∀ i, f i ∘ₗ f i = 0) (z : ker (piMap f)) (i : ι) :
    homologyPiEquiv f hf (Submodule.Quotient.mk z) i =
      Submodule.Quotient.mk ⟨z.val i, congr_fun (mem_ker.mp z.property) i⟩ := by
  simp only [homologyPiEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, homologyPiMap_apply]

/-- The inverse product-homology equivalence sends a family of classes of cycles to the class of
the family of the cycles. -/
@[simp]
theorem homologyPiEquiv_symm_mk (hf : ∀ i, f i ∘ₗ f i = 0) (z : ∀ i, ker (f i)) :
    (homologyPiEquiv f hf).symm (fun i => Submodule.Quotient.mk (z i)) =
      Submodule.Quotient.mk
        ⟨fun i => (z i : N i), mem_ker.mpr (funext fun i => mem_ker.mp (z i).property)⟩ := by
  apply (homologyPiEquiv f hf).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [homologyPiEquiv_mk]

end Pi

end Product

end Ring

section MappingCone

variable {S M N : Type*} [Semiring S] [AddCommGroup M] [Module S M] [AddCommMonoid N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

variable (d e) in
/-- The mapping cone of a linear map `f : M → N` between modules with endomorphisms `d` and `e`:
the endomorphism `(m, n) ↦ (-d m, f m + e n)` of `M × N`. It squares to zero when `d` and `e` do
and `f` is a chain map (`LinearMap.mappingCone_comp_self`). -/
def mappingCone (f : M →ₗ[S] N) : M × N →ₗ[S] M × N :=
  ((-d) ∘ₗ fst S M N).prod (f.coprod e)

/-- The mapping cone sends `(m, n)` to `(-d m, f m + e n)`. -/
@[simp]
theorem mappingCone_apply (f : M →ₗ[S] N) (x : M × N) :
    mappingCone d e f x = (-d x.1, f x.1 + e x.2) :=
  (rfl)

/-- The mapping cone of a chain map between square-zero endomorphisms squares to zero. -/
theorem mappingCone_comp_self (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) : mappingCone d e f ∘ₗ mappingCone d e f = 0 := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
  · simpa using congr($hd x.1)
  · have hfd : e (f x.1) = f (d x.1) := (congr($hf x.1)).symm
    have he2 : e (e x.2) = 0 := by simpa using congr($he x.2)
    calc
      ((mappingCone d e f ∘ₗ mappingCone d e f) x).2
        = f (-d x.1) + (e (f x.1) + e (e x.2)) := by
          simp only [comp_apply, mappingCone_apply, map_add]
      _ = (f (-d x.1) + f (d x.1)) + e (e x.2) := by
          rw [hfd, add_assoc]
      _ = f (-d x.1 + d x.1) + 0 := by
          rw [← map_add, he2]
      _ = 0 := by
          rw [neg_add_cancel, map_zero, add_zero]

/-- The map `(m, n) ↦ h m + g n` from the mapping cone of `f` to `(P, q)` is a chain map when `g`
is a chain map and `h` is a null-homotopy of `g ∘ f`, that is, `g ∘ f = q ∘ h + h ∘ d`. -/
theorem coprod_comp_mappingCone {P : Type*} [AddCommGroup P] [Module S P] {q : P →ₗ[S] P}
    {f : M →ₗ[S] N} {g : N →ₗ[S] P} {h : M →ₗ[S] P} (hg : g ∘ₗ e = q ∘ₗ g)
    (hh : g ∘ₗ f = q ∘ₗ h + h ∘ₗ d) :
    h.coprod g ∘ₗ mappingCone d e f = q ∘ₗ h.coprod g := by
  refine LinearMap.ext fun x ↦ ?_
  have hgf : g (f x.1) = q (h x.1) + h (d x.1) := congr($hh x.1)
  have hge : g (e x.2) = q (g x.2) := congr($hg x.2)
  simp only [comp_apply, mappingCone_apply, coprod_apply, map_neg, map_add, hgf, hge]
  abel

end MappingCone

section MappingConeExact

variable {S M N : Type*} [Semiring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

/-- The mapping cone of `f` is exact, every element it kills being in its image, exactly when
every relative cycle is a relative boundary: whenever `d x = 0` and `f x = e y`, there are `u` and
`v` with `d u = x` and `f u + e v = y`. -/
theorem ker_le_range_mappingCone_iff_forall_exists (f : M →ₗ[S] N) :
    ker (mappingCone d e f) ≤ range (mappingCone d e f) ↔
      ∀ x y, d x = 0 → f x = e y → ∃ u v, d u = x ∧ f u + e v = y := by
  constructor
  · intro H x y hx hxy
    -- The pair `(x, -y)` is a cycle of the cone, the boundary of some `(u, v)`.
    obtain ⟨⟨u, v⟩, huv⟩ := H (x := (x, -y)) (by simp [hx, hxy])
    simp only [mappingCone_apply, Prod.mk.injEq] at huv
    exact ⟨-u, -v, by rw [map_neg, huv.1], by rw [map_neg, map_neg, ← neg_add, huv.2, neg_neg]⟩
  · rintro H ⟨x, y⟩ hxy
    simp only [mem_ker, mappingCone_apply, Prod.mk_eq_zero, neg_eq_zero] at hxy
    obtain ⟨u, v, hu, huv⟩ := H x (-y) hxy.1 (by rw [map_neg, eq_neg_of_add_eq_zero_left hxy.2])
    exact ⟨(-u, -v), by simp [hu, ← neg_add, huv]⟩

end MappingConeExact

section Ring

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

/-- A chain map induces a bijection on homology exactly when its mapping cone is exact, that is,
when every element killed by the mapping cone is in its image. -/
theorem ker_le_range_mappingCone_iff (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) :
    ker (mappingCone d e f) ≤ range (mappingCone d e f) ↔
      Function.Bijective (homologyMap f hd he hf) := by
  have hfd (x : M) : f (d x) = e (f x) := congr($hf x)
  rw [Function.Bijective, homologyMap_injective_iff, homologyMap_surjective_iff]
  constructor
  · intro h
    refine ⟨fun m hm ⟨n, hn⟩ ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨⟨a, b⟩, hab⟩ := h (x := (m, -n)) <| by
        simp [mem_ker.mp hm, hn]
      refine ⟨-a, ?_⟩
      simpa using congr($hab.1)
    · obtain ⟨⟨a, b⟩, hab⟩ := h (x := (0, n)) <| by
        simp [mem_ker.mp hn]
      have ha : d a = 0 := neg_eq_zero.mp congr($hab.1)
      refine ⟨a, ha, b, ?_⟩
      have hab2 : f a + e b = n := congr($hab.2)
      rw [← hab2]
      abel
  · rintro ⟨hinj, hsurj⟩ ⟨m, n⟩ hmn
    simp only [mem_ker, mappingCone_apply, Prod.mk_eq_zero, neg_eq_zero] at hmn
    obtain ⟨hm, hmn⟩ := hmn
    obtain ⟨a, rfl⟩ := hinj m hm ⟨-n, by rw [map_neg, ← eq_neg_of_add_eq_zero_left hmn]⟩
    have hn : n + f a ∈ ker e := by
      rw [mem_ker, map_add, ← hfd, add_comm]
      exact hmn
    obtain ⟨b, hb, c, hc⟩ := hsurj _ hn
    refine ⟨(b - a, c), ?_⟩
    simp only [mappingCone_apply, map_sub, mem_ker.mp hb, zero_sub, neg_neg, Prod.mk.injEq,
      true_and]
    rw [hc]
    abel

end Ring

/-! ### Mapping cones of maps between free modules -/

section SumMappingCone

open Finsupp

variable {S ι κ : Type*} [Ring S]

/-- The mapping cone of a map `f : (ι →₀ S) → (κ →₀ S)` between free modules with endomorphisms
`d` and `e`, as an endomorphism of the free module `(ι ⊕ κ) →₀ S` on the disjoint union of the two
bases: `LinearMap.mappingCone d e f` transported along `Finsupp.sumFinsuppLEquivProdFinsupp`. -/
noncomputable def sumMappingCone (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (e : (κ →₀ S) →ₗ[S] (κ →₀ S))
    (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) : ((ι ⊕ κ) →₀ S) →ₗ[S] ((ι ⊕ κ) →₀ S) :=
  (sumFinsuppLEquivProdFinsupp S).symm.conjRingEquiv (mappingCone d e f)

/-- The mapping cone on `(ι ⊕ κ) →₀ S` is the mapping cone on `(ι →₀ S) × (κ →₀ S)` between the
two `Finsupp` sum-product equivalences. -/
@[simp]
theorem sumMappingCone_apply (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (e : (κ →₀ S) →ₗ[S] (κ →₀ S))
    (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (x : (ι ⊕ κ) →₀ S) :
    sumMappingCone d e f x =
      (sumFinsuppLEquivProdFinsupp S).symm (mappingCone d e f (sumFinsuppLEquivProdFinsupp S x)) :=
  (rfl)

/-- The coefficient of the mapping cone between two generators of `ι` is minus that of `d`. -/
theorem sumMappingCone_single_inl_apply_inl (d : (ι →₀ S) →ₗ[S] (ι →₀ S))
    (e : (κ →₀ S) →ₗ[S] (κ →₀ S)) (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (i j : ι) (c : S) :
    sumMappingCone d e f (Finsupp.single (.inl i) c) (.inl j) = -d (Finsupp.single i c) j := by
  simp

/-- The coefficient of the mapping cone from a generator of `ι` to a generator of `κ` is that
of `f`. -/
theorem sumMappingCone_single_inl_apply_inr (d : (ι →₀ S) →ₗ[S] (ι →₀ S))
    (e : (κ →₀ S) →ₗ[S] (κ →₀ S)) (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (i : ι) (k : κ) (c : S) :
    sumMappingCone d e f (Finsupp.single (.inl i) c) (.inr k) = f (Finsupp.single i c) k := by
  simp

/-- The mapping cone has no coefficient from a generator of `κ` to a generator of `ι`. -/
theorem sumMappingCone_single_inr_apply_inl (d : (ι →₀ S) →ₗ[S] (ι →₀ S))
    (e : (κ →₀ S) →ₗ[S] (κ →₀ S)) (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (k : κ) (i : ι) (c : S) :
    sumMappingCone d e f (Finsupp.single (.inr k) c) (.inl i) = 0 := by
  simp

/-- The coefficient of the mapping cone between two generators of `κ` is that of `e`. -/
theorem sumMappingCone_single_inr_apply_inr (d : (ι →₀ S) →ₗ[S] (ι →₀ S))
    (e : (κ →₀ S) →ₗ[S] (κ →₀ S)) (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (k k' : κ) (c : S) :
    sumMappingCone d e f (Finsupp.single (.inr k) c) (.inr k') = e (Finsupp.single k c) k' := by
  simp

/-- The mapping cone on `(ι ⊕ κ) →₀ S` of a chain map between square-zero endomorphisms squares
to zero. -/
theorem sumMappingCone_comp_self {d : (ι →₀ S) →ₗ[S] (ι →₀ S)} {e : (κ →₀ S) →ₗ[S] (κ →₀ S)}
    {f : (ι →₀ S) →ₗ[S] (κ →₀ S)} (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) :
    sumMappingCone d e f ∘ₗ sumMappingCone d e f = 0 :=
  (sumFinsuppLEquivProdFinsupp S).symm.conjRingEquiv_apply_comp_self
    (mappingCone_comp_self f hd he hf)

/-- The kernel of the mapping cone on `(ι ⊕ κ) →₀ S` lies in its range exactly when the kernel of
the mapping cone on `(ι →₀ S) × (κ →₀ S)` lies in its range. -/
theorem ker_le_range_sumMappingCone_iff {d : (ι →₀ S) →ₗ[S] (ι →₀ S)}
    {e : (κ →₀ S) →ₗ[S] (κ →₀ S)} {f : (ι →₀ S) →ₗ[S] (κ →₀ S)} :
    ker (sumMappingCone d e f) ≤ range (sumMappingCone d e f) ↔
      ker (mappingCone d e f) ≤ range (mappingCone d e f) := by
  -- Rewrite the transported cone as a composition through its application rule.
  have hcomp : sumMappingCone d e f = (sumFinsuppLEquivProdFinsupp S).symm.toLinearMap ∘ₗ
      mappingCone d e f ∘ₗ (sumFinsuppLEquivProdFinsupp S).toLinearMap :=
    LinearMap.ext fun x ↦ by simp
  rw [hcomp, LinearEquiv.ker_comp, ker_comp, range_comp, LinearEquiv.range_comp,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  exact Submodule.comap_le_comap_iff_of_surjective (LinearEquiv.surjective _)

end SumMappingCone

end LinearMap

namespace LinearEquiv

variable {S T M M' : Type*} [Ring S] [Ring T]
  [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module T M']
  {σ : S →+* T} {σ' : T →+* S} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {d : M →ₗ[S] M} {e : M' →ₗ[T] M'}

/-- A semilinear equivalence `f` intertwines `d` with `e` exactly when its inverse intertwines `e`
with `d`. -/
@[simp]
theorem symm_comp_eq_comp_symm_iff (f : M ≃ₛₗ[σ] M') :
    f.symm.toLinearMap ∘ₛₗ e = d ∘ₛₗ f.symm.toLinearMap ↔
      f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap := by
  rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc,
    LinearEquiv.eq_comp_toLinearMap_symm, eq_comm]

/-- A semilinear equivalence `f` with `f ∘ d = e ∘ f` induces an equivalence of the homologies
of the square-zero endomorphisms `d` and `e`. -/
noncomputable def homologyEquiv (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap) : d.homology hd ≃ₛₗ[σ] e.homology he :=
  LinearEquiv.ofLinearMap (LinearMap.homologyMap f.toLinearMap hd he hf)
    (LinearMap.homologyMap f.symm.toLinearMap he hd (f.symm_comp_eq_comp_symm_iff.2 hf))
    (by ext z; simp) (by ext z; simp)

/-- The equivalence of homologies sends the class of a cycle `z` to the class of `f z`. -/
@[simp]
theorem homologyEquiv_mk (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap) (z : LinearMap.ker d) :
    f.homologyEquiv hd he hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨f z, LinearMap.map_mem_ker_of_comp_eq (d := d) (e := e) f.toLinearMap hf z.property⟩ :=
  LinearMap.homologyMap_mk f.toLinearMap hd he hf z

/-- The inverse of the equivalence of homologies sends the class of a cycle `z` to the class of
`f⁻¹ z`. -/
@[simp]
theorem homologyEquiv_symm_mk (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap) (z : LinearMap.ker e) :
    (f.homologyEquiv hd he hf).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f.symm z, LinearMap.map_mem_ker_of_comp_eq (d := e) (e := d)
        f.symm.toLinearMap (f.symm_comp_eq_comp_symm_iff.2 hf) z.property⟩ :=
  LinearMap.homologyMap_mk f.symm.toLinearMap he hd (f.symm_comp_eq_comp_symm_iff.2 hf) z

/-- As a function, the equivalence of homologies induced by `f` is the map induced by `f` on
homology. -/
theorem coe_homologyEquiv (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap) :
    ⇑(f.homologyEquiv hd he hf) = LinearMap.homologyMap f.toLinearMap hd he hf :=
  funext fun z => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp

/-- A semilinear equivalence `f` induces an equivalence from the homology of a square-zero
endomorphism `d` to that of its conjugate `f ∘ d ∘ f⁻¹`. -/
noncomputable def conjHomologyEquiv (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) :
    d.homology hd ≃ₛₗ[σ] (f.conjRingEquiv d).homology (f.conjRingEquiv_apply_comp_self hd) :=
  f.homologyEquiv hd _ (f.conjRingEquiv_apply_comp d).symm

/-- The equivalence of homologies induced by conjugation sends the class of a cycle `z` to the
class of `f z`. -/
@[simp]
theorem conjHomologyEquiv_mk (f : M ≃ₛₗ[σ] M') (hd : d ∘ₗ d = 0) (z : LinearMap.ker d) :
    f.conjHomologyEquiv hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, LinearMap.map_mem_ker_of_comp_eq (d := d)
        (e := f.conjRingEquiv d) f.toLinearMap (f.conjRingEquiv_apply_comp d).symm z.property⟩ :=
  f.homologyEquiv_mk hd _ _ z

end LinearEquiv

namespace LinearMap

section RestrictScalars

variable (R : Type*) {S M : Type*} [Ring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (d : M →ₗ[S] M)

/-- Restricting the scalars of a square-zero endomorphism from `S` to `R` does not change its
concrete homology `ker d ⧸ im d` as an `R`-module. -/
noncomputable def homologyRestrictScalarsEquiv (hd : d ∘ₗ d = 0) :
    (d.restrictScalars R).homology
        (by rw [← restrictScalars_comp, hd, restrictScalars_zero]) ≃ₗ[R]
      d.homology hd :=
  (Submodule.Quotient.equiv _ _ (d.kerRestrictScalarsEquiv R).symm (by
    ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_boundariesInKer,
      LinearEquiv.coe_toLinearMap, range_restrictScalars]
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ (d.coe_kerRestrictScalarsEquiv_symm_apply R w).symm ▸ hw,
      fun hz => ⟨d.kerRestrictScalarsEquiv R z, by rwa [d.coe_kerRestrictScalarsEquiv_apply R],
        (d.kerRestrictScalarsEquiv R).symm_apply_apply z⟩⟩)).trans
    (Submodule.Quotient.restrictScalarsEquiv R d.boundariesInKer)

/-- `homologyRestrictScalarsEquiv` preserves the quotient class of a cycle. -/
@[simp]
theorem homologyRestrictScalarsEquiv_mk (hd : d ∘ₗ d = 0) (z : ker (d.restrictScalars R)) :
    d.homologyRestrictScalarsEquiv R hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.val, z.property⟩ := by
  rw [homologyRestrictScalarsEquiv, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, Submodule.Quotient.restrictScalarsEquiv_mk]
  exact congrArg _ (Subtype.ext (d.coe_kerRestrictScalarsEquiv_symm_apply R z))

/-- The inverse of `homologyRestrictScalarsEquiv` preserves the quotient class of a cycle. -/
@[simp]
theorem homologyRestrictScalarsEquiv_symm_mk (hd : d ∘ₗ d = 0) (z : ker d) :
    (d.homologyRestrictScalarsEquiv R hd).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.val, z.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, homologyRestrictScalarsEquiv_mk]

end RestrictScalars

section Lsmul

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (d : M →ₗ[S] M)

/-- Multiplication by a scalar, a chain map since it commutes with `d`, induces multiplication by
that scalar on homology. -/
@[simp]
theorem homologyMap_lsmul (hd : d ∘ₗ d = 0) (r : S) :
    homologyMap (lsmul S M r) hd hd (lsmul_comp_comm d r) = lsmul S (d.homology hd) r := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := d.homologyπ_surjective hd x
  simp only [homologyMap_homologyπ, lsmul_apply, smul_homologyπ]

end Lsmul

section Tensor

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (d : M →ₗ[S] M)

open TensorProduct

/-- Tensoring a square-zero endomorphism with the identity of a module `W` gives a square-zero
endomorphism `d ⊗ 1` of `M ⊗ W`. -/
theorem rTensor_comp_rTensor_eq_zero (W : Type*) [AddCommGroup W] [Module S W]
    (hd : d ∘ₗ d = 0) : d.rTensor W ∘ₗ d.rTensor W = 0 := by
  rw [← rTensor_comp, hd, rTensor_zero]

/-- Tensoring a module `W` with a square-zero endomorphism gives a square-zero endomorphism
`1 ⊗ d` of `W ⊗ M`. -/
theorem lTensor_comp_lTensor_eq_zero (W : Type*) [AddCommGroup W] [Module S W]
    (hd : d ∘ₗ d = 0) : d.lTensor W ∘ₗ d.lTensor W = 0 := by
  rw [← lTensor_comp, hd, lTensor_zero]

/-- The map `ker d ⊗ N → ker (d ⊗ 1)` induced by the inclusion of the cycles of `d`. -/
private noncomputable def kerTensorToKerRTensor (N : Type*) [AddCommGroup N] [Module S N] :
    ker d ⊗[S] N →ₗ[S] ker (d.rTensor N) :=
  ((ker d).subtype.rTensor N).codRestrict (ker (d.rTensor N)) fun x => by
    rw [mem_ker, ← comp_apply, ← rTensor_comp, comp_ker_subtype, rTensor_zero,
      LinearMap.zero_apply]

/-- The map `ker d ⊗ N → ker (d ⊗ 1)` is the inclusion `ker d ⊗ N → M ⊗ N` followed by
corestriction. -/
private theorem coe_kerTensorToKerRTensor (N : Type*) [AddCommGroup N] [Module S N]
    (x : ker d ⊗[S] N) :
    (d.kerTensorToKerRTensor N x : M ⊗[S] N) = (ker d).subtype.rTensor N x :=
  codRestrict_apply _ _ _

/-- The map `ker d ⊗ N → ker (d ⊗ 1)` sends `z ⊗ n` to the cycle `z ⊗ n` of `d ⊗ 1`. -/
@[simp]
private theorem kerTensorToKerRTensor_tmul (N : Type*) [AddCommGroup N] [Module S N]
    (z : ker d) (n : N) :
    d.kerTensorToKerRTensor N (z ⊗ₜ n) = ⟨(z : M) ⊗ₜ n, tmul_mem_ker_rTensor z.property n⟩ :=
  Subtype.ext <| by rw [coe_kerTensorToKerRTensor, rTensor_tmul, Submodule.coe_subtype]

/-- The map `H(d) ⊗ N → H(d ⊗ 1)` sending the class of a cycle `z` of `d`, tensored with `n`, to
the class of the cycle `z ⊗ n` of `d ⊗ 1`; a bijection when `N` is flat
(`LinearMap.homologyRTensorEquiv`). -/
private noncomputable def homologyTensorToHomologyRTensor (N : Type*) [AddCommGroup N]
    [Module S N] (hd : d ∘ₗ d = 0) :
    d.homology hd ⊗[S] N →ₗ[S] (d.rTensor N).homology (d.rTensor_comp_rTensor_eq_zero N hd) :=
  TensorProduct.lift (d.boundariesInKer.liftQ ((TensorProduct.mk S (ker d) N).compr₂
    ((d.rTensor N).boundariesInKer.mkQ ∘ₗ d.kerTensorToKerRTensor N))
    fun b ⟨m, hm⟩ => by
      ext n
      simp only [compr₂_apply, mk_apply, comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero, mem_boundariesInKer, kerTensorToKerRTensor_tmul]
      exact ⟨m ⊗ₜ n, by rw [rTensor_tmul, hm, Submodule.coe_subtype]⟩)

/-- On `ker d ⊗ N`, the map `H(d) ⊗ N → H(d ⊗ 1)` is the class of the image in `ker (d ⊗ 1)`. -/
private theorem homologyTensorToHomologyRTensor_comp_rTensor_mkQ (N : Type*) [AddCommGroup N]
    [Module S N] (hd : d ∘ₗ d = 0) :
    d.homologyTensorToHomologyRTensor N hd ∘ₗ d.boundariesInKer.mkQ.rTensor N =
      (d.rTensor N).boundariesInKer.mkQ ∘ₗ d.kerTensorToKerRTensor N := by
  ext z n
  simp [homologyTensorToHomologyRTensor]

/-- For a flat module `N`, the map `H(d) ⊗ N → H(d ⊗ 1)` is bijective: flatness identifies the
cycles of `d ⊗ 1` with `ker d ⊗ N`, and its boundaries with the image of the boundaries of `d`. -/
private theorem bijective_homologyTensorToHomologyRTensor (N : Type*) [AddCommGroup N]
    [Module S N] [Module.Flat S N] (hd : d ∘ₗ d = 0) :
    Function.Bijective (d.homologyTensorToHomologyRTensor N hd) := by
  have hcomp := d.homologyTensorToHomologyRTensor_comp_rTensor_mkQ N hd
  have hinj : Function.Injective ((ker d).subtype.rTensor N) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht => ?_, fun q => ?_⟩
  · obtain ⟨x, rfl⟩ := rTensor_surjective N (Submodule.mkQ_surjective d.boundariesInKer) t
    have hx := congr($hcomp x)
    rw [comp_apply, ht, comp_apply, eq_comm, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_boundariesInKer, coe_kerTensorToKerRTensor] at hx
    obtain ⟨y, hy⟩ := hx
    -- `d` factors through the boundaries of `d`, so `x` is the image of a tensor of boundaries.
    let d' : M →ₗ[S] d.boundariesInKer :=
      (d.codRestrict (ker d) fun m => by rw [mem_ker, ← comp_apply, hd, LinearMap.zero_apply]
        ).codRestrict d.boundariesInKer fun m => ⟨m, rfl⟩
    have hy' := congrArg (rTensor N · y)
      (show (ker d).subtype ∘ₗ d.boundariesInKer.subtype ∘ₗ d' = d from rfl)
    simp only [rTensor_comp, comp_apply] at hy'
    rw [← hinj (hy'.trans hy), ← comp_apply, ← rTensor_comp,
      (exact_subtype_mkQ _).linearMap_comp_eq_zero, rTensor_zero, LinearMap.zero_apply]
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx⟩ := (Module.Flat.rTensor_exact N (exact_subtype_ker_map d) y).mp y.property
    exact ⟨d.boundariesInKer.mkQ.rTensor N x, by
      rw [← comp_apply, hcomp, comp_apply]
      exact congrArg _ (Subtype.ext ((d.coe_kerTensorToKerRTensor N x).trans hx))⟩

/-- **Homology commutes with tensoring by a flat module.** For a square-zero endomorphism `d` of
`M` and a flat module `N`, the homology of `d ⊗ 1` on `M ⊗ N` is the homology of `d` tensored with
`N`. -/
noncomputable def homologyRTensorEquiv (N : Type*) [AddCommGroup N] [Module S N]
    [Module.Flat S N] (hd : d ∘ₗ d = 0) :
    (d.rTensor N).homology (d.rTensor_comp_rTensor_eq_zero N hd) ≃ₗ[S] d.homology hd ⊗[S] N :=
  (LinearEquiv.ofBijective _ (d.bijective_homologyTensorToHomologyRTensor N hd)).symm

/-- The inverse of `homologyRTensorEquiv` sends the class of a cycle `z` of `d`, tensored with
`n`, to the class of the cycle `z ⊗ n` of `d ⊗ 1`. -/
@[simp]
theorem homologyRTensorEquiv_symm_mk_tmul (N : Type*) [AddCommGroup N] [Module S N]
    [Module.Flat S N] (hd : d ∘ₗ d = 0) (z : ker d) (n : N) :
    (d.homologyRTensorEquiv N hd).symm (Submodule.Quotient.mk z ⊗ₜ n) =
      Submodule.Quotient.mk ⟨(z : M) ⊗ₜ n, tmul_mem_ker_rTensor z.property n⟩ := by
  simp [homologyRTensorEquiv, homologyTensorToHomologyRTensor]

end Tensor

section MappingConeHomotopy

section DiagonalGeneral

variable {S M N : Type*} [Semiring S] [AddCommGroup M] [Module S M]
  [AddCommMonoid N] [Module S N]
  (d : M →ₗ[S] M) (e : N →ₗ[S] N) (f : M →ₗ[S] N)

variable {M' N' : Type*} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (d' : M' →ₗ[S] M') (e' : N' →ₗ[S] N') (g : M' →ₗ[S] N')
  (F G : M × N →ₗ[S] M' × N') (u : M →ₗ[S] M') (v : N →ₗ[S] N')
  (h₁ : ∀ x, (F x).1 - (G x).1 = d' (u x.1) + u (d x.1))
  (h₂ : ∀ x, (F x).2 - (G x).2 = e' (v x.2) + v (e x.2) + (v (f x.1) - g (u x.1)))

include h₁ h₂

/-- Component homotopies with overlap correction `v ∘ₗ f - g ∘ₗ u` give a diagonal
homotopy between maps of cones. The shifted summand contributes the sign on `u`. -/
theorem sub_eq_of_mappingCone_diagonal_homotopy :
    F - G = mappingCone d' e' g ∘ₗ ((-u).prodMap v) +
      ((-u).prodMap v) ∘ₗ mappingCone d e f := by
  refine LinearMap.ext fun x ↦ ?_
  have hsub : (F - G) x = F x - G x := LinearMap.sub_apply F G x
  have hadd :
      (mappingCone d' e' g ∘ₗ ((-u).prodMap v) +
        ((-u).prodMap v) ∘ₗ mappingCone d e f) x =
      (mappingCone d' e' g ∘ₗ ((-u).prodMap v)) x +
        (((-u).prodMap v) ∘ₗ mappingCone d e f) x := LinearMap.add_apply _ _ x
  have hu (m : M) : (-u) m = -u m := LinearMap.neg_apply u m
  rw [hsub, hadd]
  simp only [LinearMap.comp_apply, mappingCone_apply, prodMap_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, h₁, Prod.fst_add, hu, map_neg, neg_neg]
  · simp only [Prod.snd_sub, h₂, map_add, Prod.snd_add, hu, map_neg]
    abel

end DiagonalGeneral

section DiagonalHomology

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (e : N →ₗ[S] N) (he : e ∘ₗ e = 0)
  (f : M →ₗ[S] N) (hf : f ∘ₗ d = e ∘ₗ f)

section Diagonal

variable {M' N' : Type*} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (d' : M' →ₗ[S] M') (e' : N' →ₗ[S] N') (g : M' →ₗ[S] N')
  (F G : M × N →ₗ[S] M' × N') (u : M →ₗ[S] M') (v : N →ₗ[S] N')
  (h₁ : ∀ x, (F x).1 - (G x).1 = d' (u x.1) + u (d x.1))
  (h₂ : ∀ x, (F x).2 - (G x).2 = e' (v x.2) + v (e x.2) + (v (f x.1) - g (u x.1)))

include h₁ h₂

/-- Diagonally homotopic chain maps between two cones induce equal maps on homology. -/
theorem homologyMap_mappingCone_eq_of_diagonal_homotopy
    (hd' : d' ∘ₗ d' = 0) (he' : e' ∘ₗ e' = 0) (hg : g ∘ₗ d' = e' ∘ₗ g)
    (hF : F ∘ₗ mappingCone d e f = mappingCone d' e' g ∘ₗ F)
    (hG : G ∘ₗ mappingCone d e f = mappingCone d' e' g ∘ₗ G) :
    homologyMap F (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd' he' hg) hF =
      homologyMap G (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd' he' hg) hG :=
  homologyMap_eq_of_sub_eq F G ((-u).prodMap v) _ _ hF hG
    (sub_eq_of_mappingCone_diagonal_homotopy d e f d' e' g F G u v h₁ h₂)

end Diagonal

end DiagonalHomology

/-- A chain homotopy `e ∘ h + h ∘ d = f - g` makes
`(LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h` intertwine the mapping cones of `f` and
`g`. -/
theorem refl_skewProd_refl_comp_mappingCone {S M N : Type*} [Semiring S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    {d : M →ₗ[S] M} {e : N →ₗ[S] N} {f g h : M →ₗ[S] N} (hhom : e ∘ₗ h + h ∘ₗ d = f - g) :
    ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).toLinearMap ∘ₗ
        mappingCone d e f =
      mappingCone d e g ∘ₗ
        ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).toLinearMap := by
  refine LinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_
  · simp only [comp_apply, LinearEquiv.coe_toLinearMap, mappingCone_apply,
      LinearEquiv.skewProd_apply, LinearEquiv.refl_apply]
  · have ha : e (h a) + h (d a) = f a - g a := congr($hhom a)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, mappingCone_apply,
      LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, map_neg, map_add,
      eq_sub_of_add_eq ha]
    abel

section Homology

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N} {f g : M →ₗ[S] N}
  (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ d = e ∘ₗ g)
  {h : M →ₗ[S] N} (hhom : e ∘ₗ h + h ∘ₗ d = f - g)

/-- Chain-homotopic maps induce isomorphic mapping-cone homologies. -/
noncomputable def mappingConeHomologyEquivOfHomotopy :
    (mappingCone d e f).homology (mappingCone_comp_self f hd he hf) ≃ₗ[S]
      (mappingCone d e g).homology (mappingCone_comp_self g hd he hg) :=
  ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h).homologyEquiv
    (mappingCone_comp_self f hd he hf) (mappingCone_comp_self g hd he hg)
    (refl_skewProd_refl_comp_mappingCone hhom)

/-- `mappingConeHomologyEquivOfHomotopy` sends the class of `(a, b)` to the class of
`(a, h a + b)`. -/
@[simp]
theorem mappingConeHomologyEquivOfHomotopy_mk (z : ker (mappingCone d e f)) :
    mappingConeHomologyEquivOfHomotopy hd he hf hg hhom (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z.val.1, h z.val.1 + z.val.2), by
        simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply,
          add_comm z.val.2] using
          map_mem_ker_of_comp_eq _ (refl_skewProd_refl_comp_mappingCone hhom) z.property⟩ :=
  (LinearEquiv.homologyEquiv_mk ((LinearEquiv.refl S M).skewProd (LinearEquiv.refl S N) h)
    _ _ _ z).trans <| congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      simp only [LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, add_comm z.val.2]

/-- The inverse of `mappingConeHomologyEquivOfHomotopy` sends the class of `(a, b)` to the class
of `(a, -h a + b)`. -/
@[simp]
theorem mappingConeHomologyEquivOfHomotopy_symm_mk (z : ker (mappingCone d e g)) :
    (mappingConeHomologyEquivOfHomotopy hd he hf hg hhom).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z.val.1, -h z.val.1 + z.val.2), by
        simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply,
          LinearMap.neg_apply, add_comm z.val.2] using
          map_mem_ker_of_comp_eq _ (refl_skewProd_refl_comp_mappingCone
            (h := -h) (by rw [comp_neg, neg_comp, ← neg_add, hhom, neg_sub])) z.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, mappingConeHomologyEquivOfHomotopy_mk]
  exact congrArg _ (Subtype.ext (Prod.ext rfl (add_neg_cancel_left (h z.val.1) z.val.2).symm))

end Homology

end MappingConeHomotopy

end LinearMap

/-! ### Quasi-isomorphisms of one-object complexes -/

namespace HomologicalComplex

variable {S : Type*} [Ring S] {K L : HomologicalComplex (ModuleCat S) (ComplexShape.refl Unit)}

variable (K) in
/-- The homology of a one-object complex of modules is the kernel of its differential modulo
its image, with the module structures selected by the complex. -/
noncomputable def moduleCatHomologyIso :
    K.homology () ≅ ModuleCat.of S ((K.d () ()).hom.homology K.hom_d_comp_hom_d) :=
  K.homologyIsoSc' () () () rfl rfl ≪≫ (K.d () ()).hom.homologyIso K.hom_d_comp_hom_d

variable (K) in
/-- The inverse concrete comparison sends a quotient class to the canonical categorical class. -/
theorem moduleCatHomologyIso_inv_homologyπ (z : LinearMap.ker (K.d () ()).hom) :
    K.moduleCatHomologyIso.inv ((K.d () ()).hom.homologyπ K.hom_d_comp_hom_d z) =
      K.moduleCatKerHomologyClass (rfl : (ComplexShape.refl Unit).next () = ()) z := by
  -- Expose the linear-map comparison factor so its public inverse-class equation applies.
  change (K.homologyIsoSc' () () () rfl rfl).inv
      (((K.d () ()).hom.homologyIso K.hom_d_comp_hom_d).inv
        ((K.d () ()).hom.homologyπ K.hom_d_comp_hom_d z)) = _
  rw [LinearMap.homologyIso_inv_homologyπ]
  rw [homologyIsoSc'_eq_refl]
  let y : K.cycles () := (K.sc ()).moduleCatCyclesIso.inv z
  have hy : K.moduleCatCyclesToKer () () y = z := by
    apply Subtype.ext
    rw [K.coe_moduleCatCyclesToKer]
    exact (K.sc ()).moduleCatCyclesIso_inv_iCycles_apply z
  have h := K.moduleCatKerHomologyClass_moduleCatCyclesToKer
    (rfl : (ComplexShape.refl Unit).next () = ()) y
  rw [hy] at h
  exact h.symm

variable (K) in
/-- The concrete comparison sends the canonical categorical class to its quotient class. -/
theorem moduleCatHomologyIso_hom_moduleCatKerHomologyClass
    (z : LinearMap.ker (K.d () ()).hom) :
    K.moduleCatHomologyIso.hom
        (K.moduleCatKerHomologyClass (rfl : (ComplexShape.refl Unit).next () = ()) z) =
      (K.d () ()).hom.homologyπ K.hom_d_comp_hom_d z := by
  rw [← K.moduleCatHomologyIso_inv_homologyπ, Iso.inv_hom_id_apply]

/-- The unique component of a morphism of complexes of shape `ComplexShape.refl Unit` is a chain
map in the sense of `LinearMap.homologyMap`. -/
theorem Hom.hom_f_comp_hom_d (φ : K ⟶ L) :
    (φ.f ()).hom ∘ₗ (K.d () ()).hom = (L.d () ()).hom ∘ₗ (φ.f ()).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, φ.comm]

/-- **Quasi-isomorphisms of one-object complexes are detected on `ker d ⧸ im d`.** A morphism of
complexes of modules of shape `ComplexShape.refl Unit` is a quasi-isomorphism exactly when its
unique component induces a bijection between the concrete homologies `LinearMap.homology`. -/
theorem quasiIso_iff_bijective_homologyMap (φ : K ⟶ L) :
    QuasiIso φ ↔ Function.Bijective (LinearMap.homologyMap (φ.f ()).hom K.hom_d_comp_hom_d
      L.hom_d_comp_hom_d φ.hom_f_comp_hom_d) := by
  -- Compute Mathlib's homology through the explicit left homology data of modules, whose
  -- homology is `ker d` modulo the range of `d` in `ker d`, the concrete homology up to
  -- `Submodule.quotEquivOfEq`.
  rw [quasiIso_iff, Unique.forall_iff, quasiIsoAt_iff,
    ShortComplex.quasiIso_iff_isIso_leftHomologyMap' _ (K.sc ()).moduleCatLeftHomologyData
      (L.sc ()).moduleCatLeftHomologyData, ConcreteCategory.isIso_iff_bijective]
  set ψ := (shortComplexFunctor _ _ ()).map φ
  set A := ShortComplex.leftHomologyMap' ψ (K.sc ()).moduleCatLeftHomologyData
    (L.sc ()).moduleCatLeftHomologyData
  let eK := Submodule.quotEquivOfEq _ _
    ((K.d () ()).hom.range_moduleCatToCycles_eq_boundariesInKer K.hom_d_comp_hom_d)
  let eL := Submodule.quotEquivOfEq _ _
    ((L.d () ()).hom.range_moduleCatToCycles_eq_boundariesInKer L.hom_d_comp_hom_d)
  have key (z : LinearMap.ker (K.d () ()).hom) :
      eL (A.hom (Submodule.Quotient.mk z)) =
        LinearMap.homologyMap (φ.f ()).hom K.hom_d_comp_hom_d L.hom_d_comp_hom_d
          φ.hom_f_comp_hom_d (eK (Submodule.Quotient.mk z)) := by
    have hπ : A.hom (Submodule.Quotient.mk z) = Submodule.Quotient.mk ((ShortComplex.cyclesMap' ψ
        (K.sc ()).moduleCatLeftHomologyData (L.sc ()).moduleCatLeftHomologyData).hom z) :=
      congr($(ShortComplex.leftHomologyπ_naturality' ψ
        (K.sc ()).moduleCatLeftHomologyData (L.sc ()).moduleCatLeftHomologyData).hom z)
    have hi : (L.sc ()).moduleCatLeftHomologyData.i.hom ((ShortComplex.cyclesMap' ψ
        (K.sc ()).moduleCatLeftHomologyData (L.sc ()).moduleCatLeftHomologyData).hom z) =
        (φ.f ()).hom z :=
      congr($(ShortComplex.cyclesMap'_i ψ
        (K.sc ()).moduleCatLeftHomologyData (L.sc ()).moduleCatLeftHomologyData).hom z)
    have hw : (ShortComplex.cyclesMap' ψ (K.sc ()).moduleCatLeftHomologyData
        (L.sc ()).moduleCatLeftHomologyData).hom z =
        (⟨(φ.f ()).hom z, LinearMap.map_mem_ker_of_comp_eq _ φ.hom_f_comp_hom_d z.property⟩ :
          LinearMap.ker (L.d () ()).hom) :=
      Subtype.ext hi
    rw [hπ, hw]
    simp only [eK, Submodule.quotEquivOfEq_mk, LinearMap.homologyMap_mk]
    exact Submodule.quotEquivOfEq_mk _ _ _ _
  have hA : eL ∘ A.hom = LinearMap.homologyMap (φ.f ()).hom K.hom_d_comp_hom_d
      L.hom_d_comp_hom_d φ.hom_f_comp_hom_d ∘ eK := by
    funext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact key z
  rw [← EquivLike.comp_bijective (ConcreteCategory.hom A) eL, ← EquivLike.bijective_comp eK]
  exact iff_of_eq (congrArg _ hA)

end HomologicalComplex
