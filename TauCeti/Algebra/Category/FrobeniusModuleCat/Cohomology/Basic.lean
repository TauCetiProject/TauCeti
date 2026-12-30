/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Homology.CochainComplex.Double
public import TauCeti.Algebra.Homology.Endomorphism.SubOneComplex

/-!
# Frobenius cohomology of linearized Frobenius modules

Let `M` be a linearized Frobenius module over `(S, σ)`, with `σ`-semilinear Frobenius `F`. The
*Frobenius cohomology complex* of `M` is the two-term complex

`M --(F - 1)--> M`

in degrees `0` and `1`. The differential `F - 1` is not `S`-linear: on `S = 𝔽_p[U]` with
`F = σ` the `p`-power map, `(F - 1) U = U ^ p - U` while `U • (F - 1) 1 = 0`. It is linear over
the fixed ring `S^{σ = 1}`, the subring `σ.eqLocus (RingHom.id S)` of elements with `σ a = a`,
because `F (a • m) = σ a • F m = a • F m` for such `a`. So the complex is a cochain complex of
`S^{σ = 1}`-modules, indexed by `ℤ`: the complex `Module.End.subOneComplex` of the Frobenius as an
`S^{σ = 1}`-linear endomorphism, in degrees `0` and `1`, whose general API (terms, differential,
maps and their components, vanishing of the cohomology outside degrees `0` and `1`) applies
directly.

Its cohomology is concentrated in degrees `0` and `1`: `H⁰` is the module of Frobenius-fixed
vectors `ker (F - 1) = {m | F m = m}` and `H¹` is the cokernel `M ⧸ (F - 1) M`, through the actual
inclusion into and projection from `M`. For the `p`-power Frobenius of an `𝔽_p`-algebra `S`, the
fixed ring consists of the locally constant `𝔽_p`-valued functions on `Spec S`
(`TauCeti.frobeniusFixedIdempotentEquiv`), which is bigger than `𝔽_p` when `Spec S` is
disconnected. A morphism of linearized Frobenius modules commutes with `F - 1`, so the
construction is a functor, and the identifications of `H⁰` and `H¹` are natural.
Horizontal isomorphisms induce fixed-ring-linear equivalences on `ker (F - 1)` and
`M ⧸ range (F - 1)`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.fixedRingFrobenius`: the Frobenius as an `S^{σ = 1}`-linear
  endomorphism.
* `TauCeti.FrobeniusModuleCat.frobeniusSubOne`: the `S^{σ = 1}`-linear map `F - 1`.
* `TauCeti.FrobeniusModuleCat.unitFrobenius`: `σ` as an `S^{σ = 1}`-linear endomorphism of `S`, the
  Frobenius of the unit module.
* `TauCeti.FrobeniusModuleCat.cochainComplex`: the Frobenius cohomology complex
  `M --(F - 1)--> M` in degrees `0` and `1`.
* `TauCeti.FrobeniusModuleCat.cochainComplexFunctor`: the Frobenius cohomology complex as a
  functor to cochain complexes of `S^{σ = 1}`-modules.
* `TauCeti.FrobeniusModuleCat.homologyZeroIso` and `TauCeti.FrobeniusModuleCat.homologyOneIso`:
  the identifications `H⁰ ≅ ker (F - 1)` and `H¹ ≅ M ⧸ range (F - 1)`.
* `TauCeti.FrobeniusModuleCat.kerEquivOfIso` and `TauCeti.FrobeniusModuleCat.cokerEquivOfIso`:
  fixed-ring-linear equivalences induced by horizontal isomorphisms.

## Main results

* `TauCeti.FrobeniusModuleCat.mem_ker_frobeniusSubOne`: the kernel of `F - 1` consists of the
  vectors fixed by the Frobenius.
* `TauCeti.FrobeniusModuleCat.homologyπ_homologyZeroIso_hom_subtype`: under `homologyZeroIso`, the
  inclusion of the fixed vectors into `M` is the inclusion of the degree-`0` cycles.
* `TauCeti.FrobeniusModuleCat.mkQ_homologyOneIso_inv_homologyι`: under `homologyOneIso`, the
  projection of `M` onto `M ⧸ range (F - 1)` is the projection onto the degree-`1` opcycles.
* `TauCeti.FrobeniusModuleCat.homologyZeroIso_hom_naturality` and
  `TauCeti.FrobeniusModuleCat.homologyOneIso_inv_naturality`: these identifications are natural
  in the linearized Frobenius module.
* `TauCeti.FrobeniusModuleCat.isZero_cochainComplex_homology_of_frobeniusSubOne_surjective`: if
  `F - 1` is surjective, then the cohomology vanishes outside degree `0`.
* `TauCeti.FrobeniusModuleCat.frobeniusSubOne_injective_iff_of_iso` and
  `TauCeti.FrobeniusModuleCat.frobeniusSubOne_surjective_iff_of_iso` show that injectivity and
  surjectivity of `F - 1` are preserved by horizontal isomorphisms.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 1.5.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}

section frobeniusSubOne

variable (M : FrobeniusModuleCat σ)

section Constants

variable {k : Type*} [CommSemiring k] [Algebra k S]
  [Module k M.carrier] [IsScalarTower k S M.carrier]
  (hσ : ∀ t, σ (algebraMap k S t) = algebraMap k S t)

/-- The Frobenius differential over any base semiring whose image is fixed by the shift. -/
noncomputable def frobeniusSubOneOfAlgebra : Module.End k M.carrier :=
  M.frobenius.restrictScalarsₛₗ hσ - 1

theorem frobeniusSubOneOfAlgebra_def :
    M.frobeniusSubOneOfAlgebra hσ = M.frobenius.restrictScalarsₛₗ hσ - 1 := (rfl)

@[simp]
theorem frobeniusSubOneOfAlgebra_apply (m : M.carrier) :
    M.frobeniusSubOneOfAlgebra hσ m = M.frobenius m - m := by
  rw [frobeniusSubOneOfAlgebra, LinearMap.sub_apply, LinearMap.coe_restrictScalarsₛₗ,
    one_apply_eq_self]

/-- Restricting the differential to constants preserves the fixed-vector criterion. -/
theorem mem_ker_frobeniusSubOneOfAlgebra {m : M.carrier} :
    m ∈ LinearMap.ker (M.frobeniusSubOneOfAlgebra hσ) ↔ M.frobenius m = m := by
  rw [LinearMap.mem_ker, frobeniusSubOneOfAlgebra_apply, sub_eq_zero]

variable {M} {N : FrobeniusModuleCat σ}
  [Module k N.carrier] [IsScalarTower k S N.carrier]

/-- Horizontal maps intertwine the differentials over the chosen constants. -/
theorem restrictScalars_comp_frobeniusSubOneOfAlgebra (f : M ⟶ N) :
    f.hom.f.hom.restrictScalars k ∘ₗ M.frobeniusSubOneOfAlgebra hσ =
      N.frobeniusSubOneOfAlgebra hσ ∘ₗ f.hom.f.hom.restrictScalars k := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    frobeniusSubOneOfAlgebra_apply, map_sub]
  exact congrArg (· - f.hom.f x) (map_frobenius f x)

end Constants

section KerIsoOfAlgebra

variable {k : Type*} [CommSemiring k] [Algebra k S]
  (hσ : ∀ t, σ (algebraMap k S t) = algebraMap k S t)
  {M N : FrobeniusModuleCat σ}
  [Module k M.carrier] [IsScalarTower k S M.carrier]
  [Module k N.carrier] [IsScalarTower k S N.carrier]
  (e : M ≅ N)

/-- Transport fixed vectors along a horizontal isomorphism over the constants. -/
noncomputable def kerEquivOfIsoOfAlgebra :
    LinearMap.ker (M.frobeniusSubOneOfAlgebra hσ) ≃ₗ[k]
      LinearMap.ker (N.frobeniusSubOneOfAlgebra hσ) :=
  let v : M.carrier ≃ₗ[S] N.carrier := ((forget σ).mapIso e).toLinearEquiv
  let u := v.restrictScalars k
  LinearMap.kerEquivOfComp u u (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom)

@[simp]
theorem kerEquivOfIsoOfAlgebra_apply_val (x : LinearMap.ker (M.frobeniusSubOneOfAlgebra hσ)) :
    (kerEquivOfIsoOfAlgebra hσ e x).val = e.hom.hom.f x.val := by
  exact (LinearMap.coe_kerEquivOfComp_apply _ _
    (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom) x).trans
    (Iso.toLinearEquiv_apply ((forget σ).mapIso e) x.val)

@[simp] theorem kerEquivOfIsoOfAlgebra_symm_apply_val
    (x : LinearMap.ker (N.frobeniusSubOneOfAlgebra hσ)) :
    ((kerEquivOfIsoOfAlgebra hσ e).symm x).val = e.inv.hom.f x.val := by
  have he := kerEquivOfIsoOfAlgebra_apply_val hσ e ((kerEquivOfIsoOfAlgebra hσ e).symm x)
  rw [LinearEquiv.apply_symm_apply] at he
  exact (((forget σ).mapIso e).hom_inv_id_apply
    ((kerEquivOfIsoOfAlgebra hσ e).symm x).val).symm.trans
    (congrArg e.inv.hom.f he.symm)

include e in
/-- Injectivity of `frobeniusSubOneOfAlgebra` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOneOfAlgebra_injective_iff_of_iso :
    Function.Injective (M.frobeniusSubOneOfAlgebra hσ) ↔
      Function.Injective (N.frobeniusSubOneOfAlgebra hσ) := by
  let v : M.carrier ≃ₗ[S] N.carrier := ((forget σ).mapIso e).toLinearEquiv
  let u := v.restrictScalars k
  exact (LinearEquiv.injective_iff_of_comp_eq u u
    (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom)).symm

include e in
/-- Surjectivity of `frobeniusSubOneOfAlgebra` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOneOfAlgebra_surjective_iff_of_iso :
    Function.Surjective (M.frobeniusSubOneOfAlgebra hσ) ↔
      Function.Surjective (N.frobeniusSubOneOfAlgebra hσ) := by
  let v : M.carrier ≃ₗ[S] N.carrier := ((forget σ).mapIso e).toLinearEquiv
  let u := v.restrictScalars k
  have h : u ∘ M.frobeniusSubOneOfAlgebra hσ = N.frobeniusSubOneOfAlgebra hσ ∘ u :=
    funext fun x ↦ LinearMap.congr_fun (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom) x
  rw [← EquivLike.comp_surjective _ u, h, EquivLike.surjective_comp]

end KerIsoOfAlgebra

section IsoOfAlgebra

variable {k : Type*} [CommRing k] [Algebra k S]
  (hσ : ∀ t, σ (algebraMap k S t) = algebraMap k S t)
  {M N : FrobeniusModuleCat σ}
  [Module k M.carrier] [IsScalarTower k S M.carrier]
  [Module k N.carrier] [IsScalarTower k S N.carrier]
  (e : M ≅ N)

/-- Transport obstruction classes along a horizontal isomorphism over the constants. -/
noncomputable def cokerEquivOfIsoOfAlgebra :
    (M.carrier ⧸ LinearMap.range (M.frobeniusSubOneOfAlgebra hσ)) ≃ₗ[k]
      (N.carrier ⧸ LinearMap.range (N.frobeniusSubOneOfAlgebra hσ)) :=
  let v : M.carrier ≃ₗ[S] N.carrier := ((forget σ).mapIso e).toLinearEquiv
  let u := v.restrictScalars k
  LinearMap.cokerEquivOfComp u u (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom)

@[simp]
theorem cokerEquivOfIsoOfAlgebra_mk (x : M.carrier) :
    cokerEquivOfIsoOfAlgebra hσ e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e.hom.hom.f x) := by
  exact (LinearMap.cokerEquivOfComp_mk _ _
    (restrictScalars_comp_frobeniusSubOneOfAlgebra hσ e.hom) x).trans
    (congrArg Submodule.Quotient.mk (Iso.toLinearEquiv_apply ((forget σ).mapIso e) x))

@[simp] theorem cokerEquivOfIsoOfAlgebra_symm_mk (x : N.carrier) :
    (cokerEquivOfIsoOfAlgebra hσ e).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e.inv.hom.f x) := by
  apply (cokerEquivOfIsoOfAlgebra hσ e).injective
  rw [LinearEquiv.apply_symm_apply, cokerEquivOfIsoOfAlgebra_mk]
  exact congrArg Submodule.Quotient.mk
    (((forget σ).mapIso e).inv_hom_id_apply x).symm

end IsoOfAlgebra

/-- The Frobenius of a linearized Frobenius module as an endomorphism linear over the fixed ring
`S^{σ = 1}`, which it is because the Frobenius is `σ`-semilinear. -/
noncomputable def fixedRingFrobenius : Module.End (σ.eqLocus (RingHom.id S)) M.carrier :=
  M.frobenius.restrictScalarsₛₗ (fun t ↦ t.prop)

@[simp]
theorem fixedRingFrobenius_apply (m : M.carrier) : M.fixedRingFrobenius m = M.frobenius m :=
  LinearMap.restrictScalarsₛₗ_apply (τ := RingHom.id (σ.eqLocus (RingHom.id S)))
    (fun t ↦ t.prop) M.frobenius m

/-- The map `F - 1` of a linearized Frobenius module, linear over the fixed ring `S^{σ = 1}`
because the Frobenius is `σ`-semilinear. It is not `S`-linear in general. -/
noncomputable def frobeniusSubOne : M.carrier →ₗ[σ.eqLocus (RingHom.id S)] M.carrier :=
  M.frobeniusSubOneOfAlgebra (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop)

/-- `F - 1` is the difference of the `S^{σ = 1}`-linear Frobenius and the identity. -/
theorem frobeniusSubOne_def : M.frobeniusSubOne = M.fixedRingFrobenius - 1 := (rfl)

@[simp]
theorem frobeniusSubOne_apply (m : M.carrier) : M.frobeniusSubOne m = M.frobenius m - m :=
  M.frobeniusSubOneOfAlgebra_apply (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) m

/-- The kernel of `F - 1` is the module of Frobenius-fixed vectors. -/
theorem mem_ker_frobeniusSubOne {m : M.carrier} :
    m ∈ LinearMap.ker M.frobeniusSubOne ↔ M.frobenius m = m :=
  M.mem_ker_frobeniusSubOneOfAlgebra (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop)

open MonoidalCategory in
variable (σ) in
/-- The endomorphism `σ` of `S` as a linear endomorphism over its fixed ring `S^{σ = 1}`: the
Frobenius of the unit linearized Frobenius module, whose underlying module is `S`. -/
noncomputable def unitFrobenius : Module.End (σ.eqLocus (RingHom.id S)) S :=
  (𝟙_ (FrobeniusModuleCat σ)).fixedRingFrobenius

open MonoidalCategory in
@[simp]
theorem unitFrobenius_apply (r : S) : unitFrobenius σ r = σ r :=
  ((𝟙_ (FrobeniusModuleCat σ)).fixedRingFrobenius_apply r).trans (tensorUnit_frobenius_apply r)

/-- The powers of `unitFrobenius σ` are the iterates of `σ`. -/
theorem unitFrobenius_pow_apply (k : ℕ) (r : S) : (unitFrobenius σ ^ k) r = σ^[k] r := by
  rw [pow_apply_eq_iterate, funext (unitFrobenius_apply (σ := σ))]

end frobeniusSubOne

section Complex

variable (M : FrobeniusModuleCat σ)

/-- The *Frobenius cohomology complex* `M --(F - 1)--> M` of a linearized Frobenius module, a
cochain complex of modules over the fixed ring `S^{σ = 1}` concentrated in degrees `0` and `1`. -/
noncomputable abbrev cochainComplex : CochainComplex (ModuleCat (σ.eqLocus (RingHom.id S))) ℤ :=
  M.fixedRingFrobenius.subOneComplex ComplexShape.up_rel_zero_one

/-- The `S^{σ = 1}`-linear map underlying a morphism of linearized Frobenius modules, for the
module structures on `M` and `N` restricted to the subring `S^{σ = 1}` of `S`. -/
noncomputable abbrev restrictScalarsHom {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    ModuleCat.of (σ.eqLocus (RingHom.id S)) M.carrier ⟶
      ModuleCat.of (σ.eqLocus (RingHom.id S)) N.carrier :=
  ModuleCat.ofHom (f.hom.f.hom.restrictScalars (σ.eqLocus (RingHom.id S)))

variable {M}

/-- A morphism of linearized Frobenius modules intertwines the `S^{σ = 1}`-linear Frobenius
endomorphisms. -/
theorem restrictScalarsHom_comp_fixedRingFrobenius {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (restrictScalarsHom f).hom ∘ₗ M.fixedRingFrobenius =
      N.fixedRingFrobenius ∘ₗ (restrictScalarsHom f).hom :=
  LinearMap.ext fun m ↦ by simpa using map_frobenius f m

/-- The map of Frobenius cohomology complexes induced by a morphism `f` of linearized Frobenius
modules: `f` in degrees `0` and `1`. -/
noncomputable def cochainComplexMap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    M.cochainComplex ⟶ N.cochainComplex :=
  Module.End.subOneComplexMap _ _ (restrictScalarsHom_comp_fixedRingFrobenius f)

/-- The degree-`0` component of `cochainComplexMap f` is `f`. -/
@[simp]
theorem cochainComplexMap_f_zero {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (cochainComplexMap f).f 0 =
      (M.fixedRingFrobenius.subOneComplexXIso₀ _).hom ≫ restrictScalarsHom f ≫
        (N.fixedRingFrobenius.subOneComplexXIso₀ _).inv :=
  Module.End.subOneComplexMap_f₀ _ _ _

/-- The degree-`1` component of `cochainComplexMap f` is `f`. -/
@[simp]
theorem cochainComplexMap_f_one {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (cochainComplexMap f).f 1 =
      (M.fixedRingFrobenius.subOneComplexXIso₁ _).hom ≫ restrictScalarsHom f ≫
        (N.fixedRingFrobenius.subOneComplexXIso₁ _).inv :=
  Module.End.subOneComplexMap_f₁ _ _ _

variable (M) in
/-- The identity induces the identity of Frobenius cohomology complexes. -/
@[simp]
theorem cochainComplexMap_id : cochainComplexMap (𝟙 M) = 𝟙 M.cochainComplex :=
  Module.End.subOneComplexMap_id _ _

/-- The map of Frobenius cohomology complexes induced by a composite is the composite. -/
@[simp]
theorem cochainComplexMap_comp {N P : FrobeniusModuleCat σ} (f : M ⟶ N) (g : N ⟶ P) :
    cochainComplexMap (f ≫ g) = cochainComplexMap f ≫ cochainComplexMap g :=
  Module.End.subOneComplexMap_comp _ (restrictScalarsHom f).hom
    (restrictScalarsHom_comp_fixedRingFrobenius f) (restrictScalarsHom g).hom
    (restrictScalarsHom_comp_fixedRingFrobenius g)

/-- A morphism of linearized Frobenius modules maps Frobenius-fixed vectors to Frobenius-fixed
vectors. -/
theorem ker_frobeniusSubOne_le_comap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    LinearMap.ker M.frobeniusSubOne ≤
      (LinearMap.ker N.frobeniusSubOne).comap (restrictScalarsHom f).hom :=
  Module.End.ker_sub_one_le_comap_of_comp_eq_comp (restrictScalarsHom_comp_fixedRingFrobenius f)

/-- A morphism of linearized Frobenius modules maps the image of `F - 1` into the image of
`F - 1`. -/
theorem range_frobeniusSubOne_le_comap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    LinearMap.range M.frobeniusSubOne ≤
      (LinearMap.range N.frobeniusSubOne).comap (restrictScalarsHom f).hom :=
  Module.End.range_sub_one_le_comap_of_comp_eq_comp (restrictScalarsHom_comp_fixedRingFrobenius f)

section Maps

variable {N P : FrobeniusModuleCat σ}

theorem restrictScalarsHom_apply (f : M ⟶ N) (x : M.carrier) :
    (restrictScalarsHom f).hom x = f.hom.f x := by
  rw [restrictScalarsHom, ModuleCat.hom_ofHom, LinearMap.restrictScalars_apply]

/-- Restricting scalars to the fixed ring leaves the underlying function unchanged. -/
theorem coe_restrictScalarsHom (f : M ⟶ N) :
    ⇑(restrictScalarsHom f).hom = ⇑f.hom.f :=
  funext (restrictScalarsHom_apply f)

/-- The map on fixed vectors induced by a Frobenius module morphism. -/
noncomputable def kerMap (f : M ⟶ N) :
    LinearMap.ker M.frobeniusSubOne →ₗ[σ.eqLocus (RingHom.id S)] LinearMap.ker N.frobeniusSubOne :=
  (restrictScalarsHom f).hom.restrict (fun _ hx => ker_frobeniusSubOne_le_comap f hx)

/-- The map on coinvariants induced by a Frobenius module morphism. -/
noncomputable def cokerMap (f : M ⟶ N) :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) →ₗ[σ.eqLocus (RingHom.id S)]
      N.carrier ⧸ LinearMap.range N.frobeniusSubOne :=
  (LinearMap.range M.frobeniusSubOne).mapQ _ (restrictScalarsHom f).hom
    (range_frobeniusSubOne_le_comap f)

theorem kerMap_def (f : M ⟶ N) :
    kerMap f = (restrictScalarsHom f).hom.restrict
      (fun _ hx ↦ ker_frobeniusSubOne_le_comap f hx) := (rfl)

theorem cokerMap_def (f : M ⟶ N) :
    cokerMap f = (LinearMap.range M.frobeniusSubOne).mapQ _ (restrictScalarsHom f).hom
      (range_frobeniusSubOne_le_comap f) := (rfl)

@[simp] theorem kerMap_apply_val (f : M ⟶ N) (x : LinearMap.ker M.frobeniusSubOne) :
    (kerMap f x).val = f.hom.f x.val := by
  rw [kerMap_def, LinearMap.restrict_apply, Subtype.coe_mk, restrictScalarsHom_apply]

@[simp] theorem cokerMap_mk (f : M ⟶ N) (x : M.carrier) :
    cokerMap f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.hom.f x) := by
  rw [cokerMap, Submodule.mapQ_apply, restrictScalarsHom_apply]

@[simp] theorem kerMap_id (X : FrobeniusModuleCat σ) : kerMap (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [kerMap_apply_val, id_hom_f, ModuleCat.id_apply, LinearMap.id_apply]

@[simp] theorem kerMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    kerMap (f ≫ g) = (kerMap g).comp (kerMap f) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.comp_apply, kerMap_apply_val, kerMap_apply_val, kerMap_apply_val,
    comp_hom_f, ModuleCat.comp_apply]

@[simp] theorem cokerMap_id (X : FrobeniusModuleCat σ) : cokerMap (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cokerMap_mk, id_hom_f, ModuleCat.id_apply, LinearMap.id_apply]

@[simp] theorem cokerMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    cokerMap (f ≫ g) = (cokerMap g).comp (cokerMap f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.comp_apply, cokerMap_mk, cokerMap_mk, cokerMap_mk, comp_hom_f,
    ModuleCat.comp_apply]

end Maps

variable (σ) in
/-- The Frobenius cohomology complex as a functor from linearized Frobenius modules to cochain
complexes of `S^{σ = 1}`-modules. -/
@[expose, simps]
noncomputable def cochainComplexFunctor :
    FrobeniusModuleCat σ ⥤ CochainComplex (ModuleCat (σ.eqLocus (RingHom.id S))) ℤ where
  obj M := M.cochainComplex
  map := cochainComplexMap
  map_id := cochainComplexMap_id
  map_comp := cochainComplexMap_comp

end Complex

section Homology

variable (M : FrobeniusModuleCat σ)

/-- The Frobenius cohomology complex has zero cohomology in every degree when its
differential is bijective. -/
theorem isZero_cochainComplex_homology_of_frobeniusSubOne_bijective (n : ℤ)
    (h : Function.Bijective M.frobeniusSubOne) :
    IsZero (M.cochainComplex.homology n) :=
  M.fixedRingFrobenius.isZero_subOneComplex_homology_of_sub_one_bijective
    ComplexShape.up_rel_zero_one n (M.frobeniusSubOne_def ▸ h)

variable {M} in
/-- If `F - 1` is surjective, then the Frobenius cohomology vanishes outside degree `0`. -/
theorem isZero_cochainComplex_homology_of_frobeniusSubOne_surjective
    (h : Function.Surjective M.frobeniusSubOne) {n : ℤ} (hn : n ≠ 0) :
    IsZero (M.cochainComplex.homology n) := by
  rcases eq_or_ne n 1 with rfl | hn'
  · exact (M.fixedRingFrobenius.isZero_subOneComplex_homology₁_iff _).2
      (M.frobeniusSubOne_def ▸ h)
  · exact M.fixedRingFrobenius.isZero_subOneComplex_homology _ n hn hn'

/-- The Frobenius cohomology in degree `0` is the module `ker (F - 1)` of Frobenius-fixed
vectors. -/
noncomputable def homologyZeroIso :
    M.cochainComplex.homology 0 ≅
      ModuleCat.of (σ.eqLocus (RingHom.id S)) (LinearMap.ker M.frobeniusSubOne) :=
  M.fixedRingFrobenius.subOneComplexHomologyIso₀ _

/-- Under `homologyZeroIso`, the inclusion of the Frobenius-fixed vectors into `M` is the
inclusion of the cycles in degree `0`. -/
@[reassoc (attr := simp)]
theorem homologyπ_homologyZeroIso_hom_subtype :
    M.cochainComplex.homologyπ 0 ≫ M.homologyZeroIso.hom ≫
        ModuleCat.ofHom (LinearMap.ker M.frobeniusSubOne).subtype =
      M.cochainComplex.iCycles 0 ≫ (M.fixedRingFrobenius.subOneComplexXIso₀ _).hom :=
  M.fixedRingFrobenius.homologyπ_subOneComplexHomologyIso₀_hom_subtype _

/-- The Frobenius cohomology in degree `1` is the cokernel `M ⧸ (F - 1) M`. -/
noncomputable def homologyOneIso :
    M.cochainComplex.homology 1 ≅
      ModuleCat.of (σ.eqLocus (RingHom.id S)) (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :=
  M.fixedRingFrobenius.subOneComplexHomologyIso₁ _

/-- Under `homologyOneIso`, the projection of `M` onto `M ⧸ (F - 1) M` is the projection onto the
opcycles in degree `1`. -/
@[reassoc (attr := simp)]
theorem mkQ_homologyOneIso_inv_homologyι :
    ModuleCat.ofHom (LinearMap.range M.frobeniusSubOne).mkQ ≫ M.homologyOneIso.inv ≫
        M.cochainComplex.homologyι 1 =
      (M.fixedRingFrobenius.subOneComplexXIso₁ _).inv ≫ M.cochainComplex.pOpcycles 1 :=
  M.fixedRingFrobenius.mkQ_subOneComplexHomologyIso₁_inv_homologyι _

variable {M} in
/-- The identification of `H⁰` with the Frobenius-fixed vectors is natural: the map induced by a
morphism `f` on `H⁰` is the restriction of `f` to the fixed vectors. -/
theorem homologyZeroIso_hom_naturality {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    HomologicalComplex.homologyMap (cochainComplexMap f) 0 ≫ N.homologyZeroIso.hom =
      M.homologyZeroIso.hom ≫
        ModuleCat.ofHom (kerMap f) := by
  rw [kerMap_def]
  exact Module.End.subOneComplexHomologyIso₀_hom_naturality _ _ _

variable {M} in
/-- The identification of `H¹` with `M ⧸ (F - 1) M` is natural: the map induced by a morphism
`f` on `H¹` is the map of quotients induced by `f`. -/
theorem homologyOneIso_inv_naturality {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    M.homologyOneIso.inv ≫ HomologicalComplex.homologyMap (cochainComplexMap f) 1 =
      ModuleCat.ofHom (cokerMap f) ≫ N.homologyOneIso.inv := by
  rw [cokerMap_def]
  exact Module.End.subOneComplexHomologyIso₁_inv_naturality _ _ _

end Homology

noncomputable section

/-- A horizontal map intertwines the difference operators over the fixed ring. -/
theorem restrictScalarsHom_comp_frobeniusSubOne {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (restrictScalarsHom f).hom ∘ₗ M.frobeniusSubOne =
      N.frobeniusSubOne ∘ₗ (restrictScalarsHom f).hom :=
  restrictScalars_comp_frobeniusSubOneOfAlgebra (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) f

/-- A horizontal isomorphism induces a linear equivalence between the kernels of
`frobeniusSubOne`. -/
def kerEquivOfIso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    LinearMap.ker M.frobeniusSubOne ≃ₗ[σ.eqLocus (RingHom.id S)]
      LinearMap.ker N.frobeniusSubOne :=
  kerEquivOfIsoOfAlgebra (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e

/-- Evaluating `kerEquivOfIso e` applies `e.hom.hom.f` to the underlying vector. -/
@[simp]
theorem kerEquivOfIso_apply_val {M N : FrobeniusModuleCat σ} (e : M ≅ N)
    (x : LinearMap.ker M.frobeniusSubOne) :
    (kerEquivOfIso e x).val = e.hom.hom.f x.val :=
  kerEquivOfIsoOfAlgebra_apply_val (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e x

/-- A horizontal isomorphism induces a linear equivalence between the cokernels of
`frobeniusSubOne`. -/
def cokerEquivOfIso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) ≃ₗ[σ.eqLocus (RingHom.id S)]
      (N.carrier ⧸ LinearMap.range N.frobeniusSubOne) :=
  cokerEquivOfIsoOfAlgebra (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e

/-- On quotient classes, `cokerEquivOfIso e` applies `e.hom.hom.f` to a representative. -/
@[simp]
theorem cokerEquivOfIso_mk {M N : FrobeniusModuleCat σ} (e : M ≅ N) (x : M.carrier) :
    cokerEquivOfIso e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e.hom.hom.f x) :=
  cokerEquivOfIsoOfAlgebra_mk (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e x

@[simp] theorem _root_.CategoryTheory.Iso.frobeniusModuleCat_kerEquivOfIso_toLinearMap
    {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    (kerEquivOfIso e).toLinearMap = kerMap e.hom := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((kerEquivOfIso_apply_val e x).trans (kerMap_apply_val e.hom x).symm)

@[simp] theorem _root_.CategoryTheory.Iso.frobeniusModuleCat_cokerEquivOfIso_toLinearMap
    {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    (cokerEquivOfIso e).toLinearMap = cokerMap e.hom := by
  apply Submodule.quot_hom_ext
  intro y
  exact (cokerEquivOfIso_mk e y).trans (cokerMap_mk e.hom y).symm

/-- The inverse on kernels applies the inverse bundle map. -/
@[simp] theorem kerEquivOfIso_symm_apply_val {M N : FrobeniusModuleCat σ} (e : M ≅ N)
    (x : LinearMap.ker N.frobeniusSubOne) :
    ((kerEquivOfIso e).symm x).val = e.inv.hom.f x.val :=
  kerEquivOfIsoOfAlgebra_symm_apply_val (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e x

/-- The inverse on cokernels applies the inverse map to a representative. -/
@[simp] theorem cokerEquivOfIso_symm_mk {M N : FrobeniusModuleCat σ} (e : M ≅ N) (x : N.carrier) :
    (cokerEquivOfIso e).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e.inv.hom.f x) :=
  cokerEquivOfIsoOfAlgebra_symm_mk (k := σ.eqLocus (RingHom.id S)) (fun t ↦ t.prop) e x

/-- Injectivity of `frobeniusSubOne` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOne_injective_iff_of_iso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    Function.Injective M.frobeniusSubOne ↔ Function.Injective N.frobeniusSubOne :=
  frobeniusSubOneOfAlgebra_injective_iff_of_iso (k := σ.eqLocus (RingHom.id S))
    (fun t ↦ t.prop) e

/-- Surjectivity of `frobeniusSubOne` is preserved by horizontal isomorphisms. -/
theorem frobeniusSubOne_surjective_iff_of_iso {M N : FrobeniusModuleCat σ} (e : M ≅ N) :
    Function.Surjective M.frobeniusSubOne ↔ Function.Surjective N.frobeniusSubOne :=
  frobeniusSubOneOfAlgebra_surjective_iff_of_iso (k := σ.eqLocus (RingHom.id S))
    (fun t ↦ t.prop) e

end

end TauCeti.FrobeniusModuleCat
