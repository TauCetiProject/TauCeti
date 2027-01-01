/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.TensorShear
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Hopf subalgebras

A subalgebra `A` of a Hopf algebra `H` over `R` is a **Hopf subalgebra** when comultiplication
maps `A` into the image of `A ⊗[R] A` in `H ⊗[R] H` and the antipode maps `A` into itself. When
`H` and `A` are flat over `R` (for instance over a field), the map `A ⊗[R] A → H ⊗[R] H` is
injective, so the comultiplication, counit and antipode of `H` restrict to a Hopf algebra
structure on `A` for which the inclusion is a morphism of bialgebras.

For commutative `H`, the inclusion of a Hopf subalgebra `A` is the coordinate map of a
homomorphism of affine groups `Spec H → Spec A`; over a field, the Hopf subalgebras are exactly
the coordinate rings of the quotients of `Spec H` (Waterhouse, §16.3). This file packages `A` as
an object of `CommHopfAlgCat` together with the inclusion morphism, and proves the universal
property: a morphism of commutative Hopf algebras into `H` factors, necessarily uniquely, through
the inclusion exactly when its image lies in `A`.

For `A : Subalgebra R H`, state the predicate as `A.IsHopfSubalgebra`. Given
`hA : A.IsHopfSubalgebra`, use `hA.toSubcoalgebra` for the underlying subcoalgebra. Under the
flatness hypotheses, `hA.hopfAlgebra` supplies the restricted Hopf structure and
`hA.valBialgHom` its inclusion.
For a bialgebra homomorphism `f : K →ₐc[R] H` with `hf : ∀ x, f x ∈ A`,
`hA.codRestrict f hf` is the corestriction to `A`; `hA.coe_codRestrict_apply f hf x`
identifies its value in `H` with `f x`. For a Hopf subalgebra `B` with `h : A ≤ B` and
`hB : B.IsHopfSubalgebra`, flat over `R`, `hA.inclusion hB h` is the inclusion `A → B`.

Install the restricted structure locally with `letI : HopfAlgebra R A := hA.hopfAlgebra`.
Then `hA.comul_apply x`, `hA.counit_apply x`, and `hA.coe_antipode_apply x` identify its
operations with the restricted comultiplication, ambient counit, and ambient antipode, and
`hA.comul_eq_iff x t` identifies the comultiplication of `x` through its image in `H ⊗[R] H`.

Over a field, closure under the antipode is automatic for a finite-dimensional subalgebra of a
commutative Hopf algebra which is stable under comultiplication
(`Subalgebra.IsHopfSubalgebra.of_finiteDimensional`). The shear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` of
`H ⊗ H` maps the finite-dimensional image of `A ⊗ A` injectively, hence surjectively, to itself,
and the antipode is read off from its inverse.

## Main declarations

* `Subalgebra.IsHopfSubalgebra`: a subalgebra stable under comultiplication and the
  antipode.
* `Subalgebra.IsHopfSubalgebra.map`: the image of a Hopf subalgebra under a bialgebra morphism.
* `Subalgebra.IsHopfSubalgebra.top` and `Subalgebra.IsHopfSubalgebra.range`: the whole algebra
  and the range of a bialgebra morphism of Hopf algebras are Hopf subalgebras.
* `Subalgebra.IsHopfSubalgebra.hopfAlgebra`: the restricted Hopf algebra structure, under
  flatness.
* `Subalgebra.IsHopfSubalgebra.inclusion`: the inclusion of a Hopf subalgebra in a larger one, as
  a homomorphism of bialgebras.
* `Subalgebra.IsHopfSubalgebra.of_finiteDimensional`: over a field, a finite-dimensional
  subalgebra of a commutative Hopf algebra stable under comultiplication is a Hopf subalgebra.
* `TauCeti.CommHopfAlgCat.HopfSubalgebra`: the Hopf subalgebras, ordered by inclusion.
* `TauCeti.CommHopfAlgCat.ofHopfSubalgebra`: a Hopf subalgebra as a bundled commutative Hopf
  algebra.
* `TauCeti.CommHopfAlgCat.hopfSubalgebraι`: the inclusion morphism, a bialgebra morphism which
  commutes with the antipodes and is injective, hence a monomorphism.
* `TauCeti.CommHopfAlgCat.liftHopfSubalgebra`: the factorization of a morphism with image in the
  Hopf subalgebra, with `TauCeti.CommHopfAlgCat.exists_comp_hopfSubalgebraι_iff`.

## References

* M. E. Sweedler, *Hopf Algebras* (1969), §4.1.
* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §§15.1 and 16.3.
-/

public section

open scoped TensorProduct

universe u v

namespace Subalgebra

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- A subalgebra `A` of a Hopf algebra `H` is a **Hopf subalgebra** when comultiplication maps it
into the image of `A ⊗[R] A` and the antipode maps it into itself. -/
structure IsHopfSubalgebra (A : Subalgebra R H) : Prop where
  /-- The comultiplication of an element of `A` lies in the image of `A ⊗[R] A`. -/
  comul_mem ⦃x : H⦄ : x ∈ A →
    Coalgebra.comul (R := R) x ∈
      LinearMap.range (TensorProduct.map (toSubmodule A).subtype (toSubmodule A).subtype)
  /-- The antipode maps `A` into itself. -/
  antipode_mem ⦃x : H⦄ : x ∈ A → HopfAlgebra.antipode R x ∈ A

namespace IsHopfSubalgebra

/-- The whole algebra is a Hopf subalgebra. -/
theorem top : (⊤ : Subalgebra R H).IsHopfSubalgebra where
  comul_mem x _ := by
    have hsurj : Function.Surjective (toSubmodule (⊤ : Subalgebra R H)).subtype := fun y ↦
      ⟨⟨y, Algebra.mem_top (R := R)⟩, rfl⟩
    rw [LinearMap.range_eq_top.mpr (TensorProduct.map_surjective hsurj hsurj)]
    exact Submodule.mem_top
  antipode_mem _ _ := Algebra.mem_top

variable {A : Subalgebra R H} (hA : A.IsHopfSubalgebra)
include hA

/-- The underlying subcoalgebra of a Hopf subalgebra. -/
abbrev toSubcoalgebra : TauCeti.Subcoalgebra R H where
  carrier := toSubmodule A
  comul_mem' := hA.comul_mem

/-- **The image of a Hopf subalgebra is a Hopf subalgebra.** A bialgebra morphism of Hopf algebras
maps a Hopf subalgebra onto a Hopf subalgebra. -/
theorem map {K : Type*} [Semiring K] [HopfAlgebra R K] (f : H →ₐc[R] K) :
    (A.map (f : H →ₐ[R] K)).IsHopfSubalgebra where
  -- Both underlying submodules of the image are, by definition, the image of `toSubmodule A`.
  comul_mem _ hx := (hA.toSubcoalgebra.map f.toCoalgHom).comul_mem hx
  antipode_mem := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hA.antipode_mem ha, BialgHomClass.map_antipode f a⟩

omit hA in
/-- **The range of a bialgebra morphism of Hopf algebras is a Hopf subalgebra.** -/
theorem range {K : Type*} [Semiring K] [HopfAlgebra R K] (f : H →ₐc[R] K) :
    (f : H →ₐ[R] K).range.IsHopfSubalgebra :=
  Algebra.map_top (f : H →ₐ[R] K) ▸ top.map f

variable [Module.Flat R H] [Module.Flat R A]

/-- The comultiplication of a Hopf subalgebra, valued in its own tensor square: the unique
preimage of the comultiplication of `H` under the injective map `A ⊗[R] A → H ⊗[R] H`. -/
noncomputable def comulAlgHom : A →ₐ[R] A ⊗[R] A := by
  letI : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
  let δ : A →ₗ[R] A ⊗[R] A := hA.toSubcoalgebra.comulLinearMap
  have hδ (x : A) : Algebra.TensorProduct.map A.val A.val (δ x) =
      Coalgebra.comul (R := R) (x : H) := by
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq]
    exact hA.toSubcoalgebra.map_subtype_comulLinearMap x
  refine AlgHom.ofLinearMap δ ?_ ?_
  · apply Algebra.TensorProduct.map_injective_of_flat_flat A.val A.val
      Subtype.val_injective Subtype.val_injective
    rw [hδ, map_one]
    exact map_one (Bialgebra.comulAlgHom R H)
  · intro x y
    apply Algebra.TensorProduct.map_injective_of_flat_flat A.val A.val
      Subtype.val_injective Subtype.val_injective
    rw [hδ, map_mul, hδ, hδ]
    exact map_mul (Bialgebra.comulAlgHom R H) (x : H) (y : H)

/-- The comultiplication of a Hopf subalgebra is the restriction of that of `H`. -/
@[simp]
theorem map_val_comulAlgHom (x : A) :
    Algebra.TensorProduct.map A.val A.val (hA.comulAlgHom x) =
      Coalgebra.comul (R := R) (x : H) := by
  have : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq]
  exact hA.toSubcoalgebra.map_subtype_comulLinearMap x

/-- The restriction of the antipode of `H` to a Hopf subalgebra. -/
def antipode : A →ₗ[R] A :=
  (HopfAlgebra.antipode R).restrict (p := toSubmodule A) (q := toSubmodule A)
    fun _ hx ↦ hA.antipode_mem hx

omit [Module.Flat R H] [Module.Flat R A] in
/-- The restricted antipode has the same values as the ambient antipode. -/
@[simp]
theorem coe_antipode (x : A) : (antipode hA x : H) = HopfAlgebra.antipode R (x : H) :=
  LinearMap.coe_restrict_apply (p := toSubmodule A) (q := toSubmodule A)
    (fun _ hx ↦ hA.antipode_mem hx) x

private theorem mul_antipode_rTensor_comulAlgHom (x : A) :
    LinearMap.mul' R A ((antipode hA).rTensor A (hA.comulAlgHom x)) =
      algebraMap R A (Coalgebra.counit (R := R) (x : H)) := by
  have h (t : A ⊗[R] A) :
      (LinearMap.mul' R A ((antipode hA).rTensor A t) : H) =
        LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H
          (TensorProduct.map A.val.toLinearMap A.val.toLinearMap t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [coe_antipode]
    | add s t hs ht => simp only [map_add, Subalgebra.coe_add, hs, ht]
  apply Subtype.val_injective
  have hcomul := hA.map_val_comulAlgHom x
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at hcomul
  simp [h, hcomul]

private theorem mul_antipode_lTensor_comulAlgHom (x : A) :
    LinearMap.mul' R A ((antipode hA).lTensor A (hA.comulAlgHom x)) =
      algebraMap R A (Coalgebra.counit (R := R) (x : H)) := by
  have h (t : A ⊗[R] A) :
      (LinearMap.mul' R A ((antipode hA).lTensor A t) : H) =
        LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H
          (TensorProduct.map A.val.toLinearMap A.val.toLinearMap t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [coe_antipode]
    | add s t hs ht => simp only [map_add, Subalgebra.coe_add, hs, ht]
  apply Subtype.val_injective
  have hcomul := hA.map_val_comulAlgHom x
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at hcomul
  simp [h, hcomul]

private theorem coalgebra_comul_apply (x : A) :
    letI : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
    letI : Coalgebra R A := hA.toSubcoalgebra.coalgebra
    Coalgebra.comul (R := R) x = hA.comulAlgHom x := by
  have : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
  exact hA.toSubcoalgebra.comul_apply x

private theorem coalgebra_counit_apply (x : A) :
    letI : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
    letI : Coalgebra R A := hA.toSubcoalgebra.coalgebra
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) (x : H) := by
  have : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
  exact hA.toSubcoalgebra.counit_apply x

/-- The Hopf algebra structure on a flat Hopf subalgebra of a flat Hopf algebra: comultiplication,
counit and antipode are restricted from `H`. This is not an instance because it depends on the
proof `hA`. -/
-- Expose the inherited algebra structure so instance synthesis can identify its module structure
-- with the existing subalgebra module; characteristic lemmas below expose the Hopf operations.
@[expose, instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra R A :=
  letI : Module.Flat R hA.toSubcoalgebra.toSubmodule := inferInstanceAs (Module.Flat R A)
  letI : Coalgebra R A := hA.toSubcoalgebra.coalgebra
  { Bialgebra.mk' R A
      (by simp [hA.coalgebra_counit_apply])
      (by intro a b; simp [hA.coalgebra_counit_apply])
      (by simpa only [hA.coalgebra_comul_apply] using
        map_one hA.comulAlgHom)
      (by intro a b; simpa only [hA.coalgebra_comul_apply] using map_mul hA.comulAlgHom a b) with
    antipode := antipode hA
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.comp_apply, hA.coalgebra_comul_apply, hA.coalgebra_counit_apply,
        Algebra.linearMap_apply] using hA.mul_antipode_rTensor_comulAlgHom x
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.comp_apply, hA.coalgebra_comul_apply, hA.coalgebra_counit_apply,
        Algebra.linearMap_apply] using hA.mul_antipode_lTensor_comulAlgHom x }

/-- The comultiplication of the restricted Hopf structure is the restricted algebra map. -/
@[simp]
theorem comul_apply (x : A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    Coalgebra.comul (R := R) x = hA.comulAlgHom x :=
  hA.coalgebra_comul_apply x

/-- The counit of the restricted Hopf structure is the counit of the ambient algebra. -/
@[simp]
theorem counit_apply (x : A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) (x : H) :=
  hA.coalgebra_counit_apply x

/-- An element `t` of `A ⊗ A` is the comultiplication of `x` exactly when its image in `H ⊗ H` is
the comultiplication of `x` in `H`. -/
theorem comul_eq_iff (x : A) (t : A ⊗[R] A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    Coalgebra.comul (R := R) x = t ↔
      Algebra.TensorProduct.map A.val A.val t = Coalgebra.comul (R := R) (x : H) := by
  rw [hA.comul_apply, ← hA.map_val_comulAlgHom x, (Algebra.TensorProduct.map_injective_of_flat_flat
    A.val A.val Subtype.val_injective Subtype.val_injective).eq_iff, eq_comm]

/-- The antipode of the restricted Hopf structure is the antipode of the ambient algebra. -/
@[simp]
theorem coe_antipode_apply (x : A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    ((HopfAlgebra.antipode R x : A) : H) = HopfAlgebra.antipode R (x : H) :=
  (rfl)

/-- The inclusion of a Hopf subalgebra, as a bialgebra homomorphism. -/
@[expose] noncomputable def valBialgHom :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    A →ₐc[R] H :=
  letI : HopfAlgebra R A := hA.hopfAlgebra
  BialgHom.ofAlgHom A.val (by ext; simp [hA.counit_apply])
    (by ext; simp [hA.comul_apply])

/-- The inclusion bialgebra homomorphism is the underlying subalgebra inclusion. -/
@[simp]
theorem valBialgHom_apply (x : A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    hA.valBialgHom x = (x : H) :=
  (rfl)

/-- The inclusion bialgebra homomorphism is injective. -/
theorem valBialgHom_injective :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    Function.Injective hA.valBialgHom := fun x y h ↦
  Subtype.ext (by rwa [hA.valBialgHom_apply, hA.valBialgHom_apply] at h)

/-- Corestrict a bialgebra homomorphism whose image lies in a Hopf subalgebra. -/
noncomputable def codRestrict {K : Type*} [Semiring K] [Bialgebra R K]
    (f : K →ₐc[R] H) (hf : ∀ x, f x ∈ A) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    K →ₐc[R] A :=
  letI : HopfAlgebra R A := hA.hopfAlgebra
  f.codRestrictOfInjective hA.valBialgHom hA.valBialgHom_injective fun x ↦
    (AlgHom.mem_range _).mpr ⟨⟨f x, hf x⟩, hA.valBialgHom_apply ⟨f x, hf x⟩⟩

/-- Corestriction preserves the values of the original bialgebra homomorphism. -/
@[simp]
theorem coe_codRestrict_apply {K : Type*} [Semiring K] [Bialgebra R K]
    (f : K →ₐc[R] H) (hf : ∀ x, f x ∈ A) (x : K) :
    letI : HopfAlgebra R A := hA.hopfAlgebra
    (hA.codRestrict f hf x : H) = f x := by
  let : HopfAlgebra R A := hA.hopfAlgebra
  rw [← hA.valBialgHom_apply, codRestrict]
  exact BialgHom.codRestrictOfInjective_comp_apply f hA.valBialgHom _ _ x

variable {B : Subalgebra R H} [Module.Flat R B] (hB : B.IsHopfSubalgebra) (h : A ≤ B)

/-- The inclusion of a Hopf subalgebra `A` in a Hopf subalgebra `B` that contains it, as a
homomorphism of bialgebras. -/
noncomputable def inclusion :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    A →ₐc[R] B :=
  letI := hA.hopfAlgebra
  hB.codRestrict hA.valBialgHom fun x ↦ h (hA.valBialgHom_apply x ▸ x.property)

/-- The inclusion `A → B` does not change the element of `H`. -/
@[simp]
theorem coe_inclusion_apply (x : A) :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    (hA.inclusion hB h x : H) = x :=
  letI := hA.hopfAlgebra
  (hB.coe_codRestrict_apply hA.valBialgHom _ x).trans (hA.valBialgHom_apply x)

/-- The algebra homomorphism underlying the inclusion `A → B` is `Subalgebra.inclusion`. -/
@[simp]
theorem inclusion_toAlgHom :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    (hA.inclusion hB h).toAlgHom = Subalgebra.inclusion h :=
  letI := hA.hopfAlgebra
  letI := hB.hopfAlgebra
  AlgHom.ext fun x ↦ Subtype.ext <| by
    rw [BialgHom.coe_toAlgHom, hA.coe_inclusion_apply hB h, Subalgebra.coe_inclusion]

/-- The inclusion `A → B` followed by the inclusion `B → H` is the inclusion `A → H`. -/
@[simp]
theorem valBialgHom_comp_inclusion :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    hB.valBialgHom.comp (hA.inclusion hB h) = hA.valBialgHom :=
  letI := hA.hopfAlgebra
  letI := hB.hopfAlgebra
  BialgHom.ext fun x ↦ by
    rw [BialgHom.comp_apply, hB.valBialgHom_apply, hA.coe_inclusion_apply hB h,
      hA.valBialgHom_apply]

/-- The inclusion `A → B` is injective. -/
theorem inclusion_injective :
    letI := hA.hopfAlgebra
    letI := hB.hopfAlgebra
    Function.Injective (hA.inclusion hB h) := fun x y hxy ↦
  Subtype.ext <| by rw [← hA.coe_inclusion_apply hB h x, hxy, hA.coe_inclusion_apply hB h y]

end IsHopfSubalgebra

namespace IsHopfSubalgebra

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] {A : Subalgebra k H}

/-- The image of `A ⊗ A` in `H ⊗ H` is stable under the shear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` when
comultiplication maps `A` into it. -/
private theorem tensorShearMulRight_mem_range
    (hA : ∀ ⦃x : H⦄, x ∈ A → Coalgebra.comul (R := k) x ∈
      LinearMap.range (TensorProduct.map (toSubmodule A).subtype (toSubmodule A).subtype))
    (t : A ⊗[k] A) :
    TauCeti.HopfAlgebra.tensorShearMulRight (R := k)
        (Algebra.TensorProduct.map A.val A.val t) ∈
      LinearMap.range (Algebra.TensorProduct.map A.val A.val).toLinearMap := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simpa only [map_add] using add_mem hs ht
  | tmul a b =>
    obtain ⟨s, hs⟩ := hA b.property
    have hs : Algebra.TensorProduct.map A.val A.val s = Coalgebra.comul (R := k) (b : H) := by
      rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
        TensorProduct.AlgebraTensorModule.map_eq]
      exact hs
    refine ⟨(a ⊗ₜ[k] (1 : A)) * s, ?_⟩
    rw [AlgHom.toLinearMap_apply, map_mul, hs]
    simp [TauCeti.HopfAlgebra.tensorShearMulRight_tmul]

/-- **A finite-dimensional subbialgebra is a Hopf subalgebra.** Over a field, a
finite-dimensional subalgebra of a commutative Hopf algebra which comultiplication maps into the
image of its tensor square is closed under the antipode.

The shear `a ⊗ b ↦ (a ⊗ 1) Δ(b)` of `H ⊗ H` restricts to an injective, hence bijective,
endomorphism of the finite-dimensional image of `A ⊗ A`. Its inverse sends `1 ⊗ b` to
`(S ⊗ id) Δ(b)`, which `id ⊗ ε` carries to `S(b)`. -/
theorem of_finiteDimensional [FiniteDimensional k A]
    (hA : ∀ ⦃x : H⦄, x ∈ A → Coalgebra.comul (R := k) x ∈
      LinearMap.range (TensorProduct.map (toSubmodule A).subtype (toSubmodule A).subtype)) :
    A.IsHopfSubalgebra where
  comul_mem := hA
  antipode_mem := by
    intro b hb
    let φ := Algebra.TensorProduct.map A.val A.val
    let T := TauCeti.HopfAlgebra.tensorShearMulRight (R := k) (H := H)
    let V := LinearMap.range φ.toLinearMap
    have hTV : ∀ w ∈ V, T w ∈ V := by
      rintro _ ⟨t, rfl⟩
      exact tensorShearMulRight_mem_range hA t
    let T' : V →ₗ[k] V := T.toLinearMap.restrict hTV
    have hT' : Function.Surjective T' :=
      LinearMap.injective_iff_surjective.mp fun x y hxy ↦
        Subtype.ext (T.injective (congrArg Subtype.val hxy))
    obtain ⟨w, hw⟩ := hT' ⟨1 ⊗ₜ[k] b, (1 : A) ⊗ₜ[k] ⟨b, hb⟩, by simp [φ]⟩
    have hw : T w = 1 ⊗ₜ[k] b := congrArg Subtype.val hw
    have hmem : T.symm (1 ⊗ₜ[k] b) ∈ V := by
      rw [← hw, T.symm_apply_apply]
      exact w.property
    rw [TauCeti.HopfAlgebra.tensorShearMulRight_symm_tmul, ← Algebra.TensorProduct.one_def,
      one_mul] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq] at ht
    have h := congrArg (LinearMap.tensorComponent (Coalgebra.counit (R := k))) ht
    rw [LinearMap.tensorComponent_map, LinearMap.tensorComponent_map, LinearMap.comp_id,
      LinearMap.tensorComponent_def (Coalgebra.counit (R := k) (A := H))] at h
    simp only [AlgHom.toLinearMap_apply, coe_val, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h
    rw [← h]
    exact (LinearMap.tensorComponent _ t).property

end IsHopfSubalgebra

end Subalgebra

namespace TauCeti.CommHopfAlgCat

open CategoryTheory

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} {A : Subalgebra R H}

variable (H) in
/-- The Hopf subalgebras of a commutative Hopf algebra, ordered by inclusion. -/
abbrev HopfSubalgebra : Type v :=
  {B : Subalgebra R H // B.IsHopfSubalgebra}

variable [Module.Flat R H] [Module.Flat R A]

/-- A flat Hopf subalgebra of a flat commutative Hopf algebra, as a bundled commutative Hopf
algebra. -/
noncomputable abbrev ofHopfSubalgebra (hA : A.IsHopfSubalgebra) :
    _root_.CommHopfAlgCat.{v} R :=
  letI : HopfAlgebra R A := hA.hopfAlgebra
  _root_.CommHopfAlgCat.of R A

/-- The inclusion of a Hopf subalgebra as a morphism of commutative Hopf algebras. -/
@[expose] noncomputable def hopfSubalgebraι (hA : A.IsHopfSubalgebra) :
    ofHopfSubalgebra hA ⟶ H :=
  _root_.CommHopfAlgCat.ofHom hA.valBialgHom

/-- The inclusion morphism of a Hopf subalgebra is the inclusion of the underlying subalgebra. -/
@[simp]
theorem hopfSubalgebraι_apply (hA : A.IsHopfSubalgebra) (x : A) :
    (hopfSubalgebraι hA).hom x = x :=
  (rfl)

/-- The ring homomorphism underlying the inclusion morphism of a Hopf subalgebra is the inclusion
of the underlying subalgebra. -/
theorem toRingHom_hopfSubalgebraι (hA : A.IsHopfSubalgebra) :
    (hopfSubalgebraι hA).hom.toAlgHom.toRingHom = A.val.toRingHom :=
  RingHom.ext (hopfSubalgebraι_apply hA)

/-- The range of the inclusion morphism of a Hopf subalgebra is the Hopf subalgebra. -/
@[simp]
theorem range_hopfSubalgebraι (hA : A.IsHopfSubalgebra) :
    (hopfSubalgebraι hA).hom.toAlgHom.range = A :=
  A.range_val

/-- The inclusion morphism of a Hopf subalgebra is injective. -/
theorem hopfSubalgebraι_injective (hA : A.IsHopfSubalgebra) :
    Function.Injective (hopfSubalgebraι hA).hom :=
  hA.valBialgHom_injective

instance (hA : A.IsHopfSubalgebra) : Mono (hopfSubalgebraι hA) :=
  ConcreteCategory.mono_of_injective _ (hopfSubalgebraι_injective hA)

/-- A morphism of commutative Hopf algebras whose image lies in a Hopf subalgebra, corestricted
to that Hopf subalgebra. -/
noncomputable def liftHopfSubalgebra (hA : A.IsHopfSubalgebra) (f : K ⟶ H)
    (hf : ∀ x, f.hom x ∈ A) : K ⟶ ofHopfSubalgebra hA :=
  _root_.CommHopfAlgCat.ofHom (hA.codRestrict f.hom hf)

/-- The corestricted morphism has the same values as the original one. -/
@[simp]
theorem coe_liftHopfSubalgebra_apply (hA : A.IsHopfSubalgebra) (f : K ⟶ H)
    (hf : ∀ x, f.hom x ∈ A) (x : K) :
    ((liftHopfSubalgebra hA f hf).hom x : H) = f.hom x :=
  hA.coe_codRestrict_apply f.hom hf x

/-- The corestriction followed by the inclusion is the original morphism. -/
@[reassoc (attr := simp)]
theorem liftHopfSubalgebra_comp_hopfSubalgebraι (hA : A.IsHopfSubalgebra) (f : K ⟶ H)
    (hf : ∀ x, f.hom x ∈ A) : liftHopfSubalgebra hA f hf ≫ hopfSubalgebraι hA = f := by
  ext x
  exact coe_liftHopfSubalgebra_apply hA f hf x

/-- A morphism into a Hopf subalgebra is determined by its composite with the inclusion. -/
theorem liftHopfSubalgebra_unique (hA : A.IsHopfSubalgebra) (f : K ⟶ H)
    (hf : ∀ x, f.hom x ∈ A) (g : K ⟶ ofHopfSubalgebra hA) (hg : g ≫ hopfSubalgebraι hA = f) :
    g = liftHopfSubalgebra hA f hf :=
  (cancel_mono (hopfSubalgebraι hA)).mp (by rw [hg, liftHopfSubalgebra_comp_hopfSubalgebraι])

/-- **Universal property of a Hopf subalgebra.** A morphism of commutative Hopf algebras into `H`
factors through the inclusion of a Hopf subalgebra `A` exactly when its image lies in `A`. -/
theorem exists_comp_hopfSubalgebraι_iff (hA : A.IsHopfSubalgebra) (f : K ⟶ H) :
    (∃ g : K ⟶ ofHopfSubalgebra hA, g ≫ hopfSubalgebraι hA = f) ↔ ∀ x, f.hom x ∈ A := by
  refine ⟨?_, fun hf ↦ ⟨_, liftHopfSubalgebra_comp_hopfSubalgebraι hA f hf⟩⟩
  rintro ⟨g, rfl⟩ x
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  exact (hopfSubalgebraι_apply hA _).symm ▸ (g.hom x : A).property

end TauCeti.CommHopfAlgCat
