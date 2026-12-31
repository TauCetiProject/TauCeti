/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.Algebra.Coalgebra.Comodule.DescOfSurjective
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Bialgebra.Equiv

/-!
# The fixed subcomodule

Let `C` be a coalgebra with a distinguished element `1`, and let `M` be a right `C`-comodule. The
vectors `v` with `coact v = v ⊗ 1` form a submodule, and it is a subcomodule because its own
coaction already lands in it. For the comodule attached to a representation of an affine group
this is the submodule of vectors the group fixes. Comodule morphisms induce linear maps on these
invariant vectors; these maps preserve identities, composition, and injectivity. An injective
morphism also reflects invariant vectors when the coalgebra is flat, and so does a morphism that is
injective on a submodule `p`, for vectors whose coaction lies in the image of `p ⊗ C`. Again for a
flat coalgebra, let `f` and `g` be morphisms out of `M` such that `f x = f y` implies `g x = g y`.
If `f m` is invariant, then so is `g m`.

The consequences of complete reducibility for this subcomodule are proved in
`TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive`. They show that a linearly reductive
unipotent group acts trivially. Exactness on invariant vectors for arbitrary representations
is proved in `TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Fixed`.

## Main declarations

* `TauCeti.Comodule.fixedSubcomodule`: the subcomodule of vectors with coaction `v ↦ v ⊗ 1`.
* `TauCeti.Comodule.mem_fixedSubcomodule` and `TauCeti.Comodule.fixedSubcomodule_eq_top_iff`: its
  membership and triviality characterizations.
* `Function.Surjective.fixedSubcomodule_eq_top`: the trivial group acts trivially.
* `TauCeti.Comodule.fixedSubcomodule_self_eq_top`: a comodule over the base ring has trivial
  coaction.
* `IsSMulRegular.mem_fixedSubcomodule_of_smul_mem`: the fixed vectors are closed under division by
  a scalar that is regular on `M ⊗ C`.
* `TauCeti.Comodule.coactSubTmulOne` and `TauCeti.Comodule.ker_coactSubTmulOne`: the difference
  `m ↦ coact m - m ⊗ 1` between the coaction and the linear map `m ↦ m ⊗ 1`, and its kernel.
* `TauCeti.Comodule.Hom.fixedMap`: the induced linear map on invariant vectors.
* `TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective_rTensor`: reflection of invariance
  along comodule morphisms that stay injective after the tensor product with `C`.
* `TauCeti.Comodule.Hom.ofFixed`: conversely, a linear map from a comodule with trivial coaction
  into the invariant vectors of another comodule, as a comodule morphism.
* `TauCeti.Comodule.Hom.mem_fixedSubcomodule_of_injOn`: reflection of invariance along comodule
  morphisms that are injective on a submodule, over a flat coalgebra.
* `TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective`: reflection of invariance along
  injective comodule morphisms over a flat coalgebra.
* `TauCeti.Comodule.Hom.mem_fixedSubcomodule_of_factorsThrough`: over a flat coalgebra, `g m` is
  invariant if `f m` is and the values of `g` are determined by those of `f`.
* `TauCeti.Comodule.decompose_mem_fixedSubcomodule`: for a decomposition into pieces preserved by
  the coaction, the components of an invariant vector are invariant.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable (R : Type u) (C : Type v) (M : Type w)
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [One C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The subcomodule of vectors fixed by the coaction: those `v` with `coact v = v ⊗ 1`.

For the comodule of a representation of an affine group this is the submodule of invariants. -/
def fixedSubcomodule : Subcomodule R C M where
  carrier :=
    LinearMap.eqLocus (coact (R := R) (C := C) (M := M)) ((TensorProduct.mk R M C).flip 1)
  coact_mem' := by
    intro m hm
    have hm' : coact (R := R) (C := C) (M := M) m = m ⊗ₜ[R] (1 : C) := by
      simpa only [LinearMap.flip_apply, TensorProduct.mk_apply] using
        LinearMap.mem_eqLocus.mp hm
    exact ⟨(⟨m, hm⟩ : LinearMap.eqLocus (coact (R := R) (C := C) (M := M))
        ((TensorProduct.mk R M C).flip 1)) ⊗ₜ[R] (1 : C), by
          simpa only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype] using
            hm'.symm⟩

variable {R C M}

/-- Membership in the fixed subcomodule: `m` is fixed exactly when `coact m = m ⊗ 1`. -/
@[simp]
theorem mem_fixedSubcomodule {m : M} :
    m ∈ fixedSubcomodule R C M ↔ coact (R := R) (C := C) (M := M) m = m ⊗ₜ[R] (1 : C) :=
  Iff.rfl

/-- The fixed subcomodule is everything exactly when the coaction is trivial on every vector. -/
@[simp]
theorem fixedSubcomodule_eq_top_iff :
    fixedSubcomodule R C M = ⊤ ↔
      ∀ m : M, coact (R := R) (C := C) (M := M) m = m ⊗ₜ[R] (1 : C) :=
  ⟨fun h m ↦ mem_fixedSubcomodule.mp (h ▸ Subcomodule.mem_top m),
    fun h ↦ Subcomodule.ext fun m ↦ by simp [h m]⟩

/-- If every element of the bialgebra `C` is a scalar, then every `C`-comodule has trivial coaction.
This says that the trivial group acts trivially. -/
theorem _root_.Function.Surjective.fixedSubcomodule_eq_top {R C M : Type*} [CommSemiring R]
    [Semiring C] [Bialgebra R C] [AddCommMonoid M] [Module R M] [Comodule R C M]
    (h : Function.Surjective (algebraMap R C)) : fixedSubcomodule R C M = ⊤ := by
  refine fixedSubcomodule_eq_top_iff.mpr fun m ↦ ?_
  let e : C ≃ₗ[R] R := (Bialgebra.counitBialgEquivOfSurjective h).toAlgEquiv.toLinearEquiv
  have he : e.toLinearMap = Coalgebra.counit :=
    LinearMap.ext (Bialgebra.counitBialgEquivOfSurjective_apply h)
  refine (e.lTensor M).injective ?_
  rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_lTensor, he, lTensor_counit_coact,
    LinearMap.lTensor_tmul, Bialgebra.counit_one]

/-- Every comodule over the base ring, regarded as a coalgebra over itself, has trivial coaction. -/
@[simp]
theorem fixedSubcomodule_self_eq_top (R : Type u) (M : Type w) [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Comodule R R M] : fixedSubcomodule R R M = ⊤ :=
  Function.Surjective.fixedSubcomodule_eq_top Function.surjective_id

/-- The difference `m ↦ coact m - m ⊗ 1` between the coaction and the linear map `m ↦ m ⊗ 1`. If `C`
is a bialgebra, the map `m ↦ m ⊗ 1` is the trivial coaction. -/
noncomputable def coactSubTmulOne (R C M : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [One C] [AddCommGroup M] [Module R M] [Comodule R C M] :
    M →ₗ[R] M ⊗[R] C :=
  coact (R := R) (C := C) (M := M) - (TensorProduct.mk R M C).flip 1

/-- `coactSubTmulOne` is the coaction minus the map `m ↦ m ⊗ 1`. -/
theorem coactSubTmulOne_def (R C M : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [One C] [AddCommGroup M] [Module R M] [Comodule R C M] :
    coactSubTmulOne R C M = coact (R := R) (C := C) (M := M) - (TensorProduct.mk R M C).flip 1 :=
  (rfl)

/-- The value of `coactSubTmulOne` at an element. -/
@[simp]
theorem coactSubTmulOne_apply (R C M : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [One C] [AddCommGroup M] [Module R M] [Comodule R C M] (m : M) :
    coactSubTmulOne R C M m = coact (R := R) (C := C) m - m ⊗ₜ[R] 1 := by
  rw [coactSubTmulOne_def, LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.mk_apply]

/-- The fixed vectors are the kernel of the map `m ↦ coact m - m ⊗ 1`. -/
theorem ker_coactSubTmulOne (R C M : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [One C] [AddCommGroup M] [Module R M] [Comodule R C M] :
    LinearMap.ker (coactSubTmulOne R C M) = (fixedSubcomodule R C M).toSubmodule := by
  ext m
  simp [sub_eq_zero]

/-- If a scalar `r` is regular on `M ⊗ C` and `r • m` is a fixed vector, then `m` is a fixed
vector. -/
theorem _root_.IsSMulRegular.mem_fixedSubcomodule_of_smul_mem {r : R}
    (hr : IsSMulRegular (M ⊗[R] C) r) {m : M} (hm : r • m ∈ fixedSubcomodule R C M) :
    m ∈ fixedSubcomodule R C M := by
  rw [mem_fixedSubcomodule] at hm ⊢
  exact hr (by simpa only [map_smul, TensorProduct.smul_tmul'] using hm)

namespace Hom

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- A comodule morphism sends invariant vectors to invariant vectors. -/
theorem mem_fixedSubcomodule (f : Hom R C M N) {m : M}
    (hm : m ∈ fixedSubcomodule R C M) : f m ∈ fixedSubcomodule R C N := by
  rw [Comodule.mem_fixedSubcomodule] at hm ⊢
  rw [← f.map_coact_apply, hm]
  simp

/-- A comodule morphism that stays injective after the tensor product with `C` reflects invariant
vectors. If `C` is flat, it is enough that the morphism is injective
(`TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective`). -/
theorem mem_fixedSubcomodule_iff_of_injective_rTensor (f : Hom R C M N)
    (hf : Function.Injective (f.toLinearMap.rTensor C)) (m : M) :
    f m ∈ fixedSubcomodule R C N ↔ m ∈ fixedSubcomodule R C M := by
  rw [Comodule.mem_fixedSubcomodule, Comodule.mem_fixedSubcomodule, ← hf.eq_iff,
    LinearMap.rTensor_tmul, f.coe_toLinearMap, LinearMap.rTensor_def, f.map_coact_apply]

/-- The restriction of a comodule morphism to invariant vectors. -/
def fixedMap (f : Hom R C M N) :
    fixedSubcomodule R C M →ₗ[R] fixedSubcomodule R C N :=
  f.toLinearMap.restrict fun _ hm ↦ f.mem_fixedSubcomodule hm

/-- On underlying vectors, the induced map on invariants is the original morphism. -/
@[simp]
theorem fixedMap_apply (f : Hom R C M N) (m : fixedSubcomodule R C M) :
    (f.fixedMap m : N) = f m :=
  (rfl)

/-- Restricting the identity morphism gives the identity on invariants. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem fixedMap_id : (Hom.id R C M).fixedMap = LinearMap.id := by
  ext m
  rfl

/-- Restriction to invariants respects composition. -/
@[simp]
theorem fixedMap_comp {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R C P]
    (g : Hom R C N P) (f : Hom R C M N) :
    (g.comp f).fixedMap = g.fixedMap.comp f.fixedMap := by
  ext m
  rfl

/-- An injective comodule morphism induces an injective map on invariants. -/
theorem fixedMap_injective (f : Hom R C M N) (hf : Function.Injective f) :
    Function.Injective f.fixedMap := by
  intro x y h
  apply Subtype.ext
  exact hf (congrArg Subtype.val h)

/-- A linear map from a comodule with trivial coaction into the invariant vectors of `N` is a
comodule morphism. -/
def ofFixed (hM : fixedSubcomodule R C M = ⊤) (g : M →ₗ[R] N)
    (hg : ∀ m, g m ∈ fixedSubcomodule R C N) : Hom R C M N where
  toLinearMap := g
  map_coact := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, fixedSubcomodule_eq_top_iff.mp hM m, LinearMap.comp_apply,
      Comodule.mem_fixedSubcomodule.mp (hg m), TensorProduct.map_tmul, LinearMap.id_apply]

/-- The linear map underlying `ofFixed` is the given one. -/
@[simp]
theorem ofFixed_toLinearMap (hM : fixedSubcomodule R C M = ⊤) (g : M →ₗ[R] N)
    (hg : ∀ m, g m ∈ fixedSubcomodule R C N) : (ofFixed hM g hg).toLinearMap = g :=
  (rfl)

/-- The morphism `ofFixed` acts as the given linear map. -/
@[simp]
theorem ofFixed_apply (hM : fixedSubcomodule R C M = ⊤) (g : M →ₗ[R] N)
    (hg : ∀ m, g m ∈ fixedSubcomodule R C N) (m : M) : ofFixed hM g hg m = g m :=
  (rfl)

end Hom

/-- If a comodule is decomposed into submodules each of which the coaction maps into its tensor
product with `C`, then every homogeneous component of an invariant vector is invariant. For the
symmetric algebra of a comodule with its polynomial grading, the homogeneous components of an
invariant polynomial are invariant. -/
theorem decompose_mem_fixedSubcomodule {ι : Type*} [DecidableEq ι] (𝒜 : ι → Submodule R M)
    [DirectSum.Decomposition 𝒜]
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, coact (R := R) (C := C) x ∈ DirectSum.decomposeTensor 𝒜 C i)
    {x : M} (hx : x ∈ fixedSubcomodule R C M) (i : ι) :
    (DirectSum.decompose 𝒜 x i : M) ∈ fixedSubcomodule R C M := by
  -- The projection onto the `i`-th component commutes with the coaction.
  let p : M →ₗ[R] M := (𝒜 i).subtype ∘ₗ DirectSum.component R ι (fun j ↦ 𝒜 j) i ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hp (y : M) : p y = DirectSum.decompose 𝒜 y i := (rfl)
  have hcomm (y : M) : coact (R := R) (C := C) (p y) = p.rTensor C (coact y) := by
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | @homogeneous j y =>
      obtain ⟨z, hz⟩ := DirectSum.decomposeTensor_apply (ℳ := 𝒜) (N := C) ▸ h𝒜 j y y.property
      rw [← hz, ← LinearMap.rTensor_comp_apply]
      by_cases hji : j = i
      · subst hji
        have hpj : p ∘ₗ (𝒜 j).subtype = (𝒜 j).subtype :=
          LinearMap.ext fun y ↦ by
            rw [LinearMap.comp_apply, Submodule.subtype_apply, hp,
              DirectSum.decompose_of_mem_same 𝒜 y.property]
        rw [hpj, hz, hp, DirectSum.decompose_of_mem_same 𝒜 y.property]
      · have hpj : p ∘ₗ (𝒜 j).subtype = 0 :=
          LinearMap.ext fun y ↦ by
            rw [LinearMap.comp_apply, Submodule.subtype_apply, hp,
              DirectSum.decompose_of_mem_ne 𝒜 y.property hji, LinearMap.zero_apply]
        rw [hpj, LinearMap.rTensor_zero, LinearMap.zero_apply, hp,
          DirectSum.decompose_of_mem_ne 𝒜 y.property hji, map_zero]
  rw [mem_fixedSubcomodule, ← hp, hcomm, mem_fixedSubcomodule.1 hx, LinearMap.rTensor_tmul]

end TauCeti.Comodule

namespace TauCeti.Comodule.Hom

universe u v w x

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [One C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N] [Module.Flat R C]

/-- Over a flat coalgebra, let `f` be a comodule morphism that is injective on a submodule `p`, and
let `m` be a vector whose coaction lies in the image of `p ⊗ C`, so that `m ∈ p`. If `f m` is
invariant, then so is `m`. The submodule `p` need not be a subcomodule. -/
theorem mem_fixedSubcomodule_of_injOn (f : Hom R C M N) {p : Submodule R M} (hf : Set.InjOn f p)
    {m : M} (hm : coact (R := R) (C := C) m ∈ LinearMap.range (p.subtype.rTensor C))
    (hfm : f m ∈ fixedSubcomodule R C N) : m ∈ fixedSubcomodule R C M := by
  have hmp : m ∈ p := mem_of_coact_mem_range hm
  obtain ⟨t, ht⟩ := hm
  -- By flatness, `f ⊗ id` is injective on `p ⊗ C`, and it identifies `t` with `m ⊗ 1`.
  have ht' : t = ⟨m, hmp⟩ ⊗ₜ[R] 1 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (f.toLinearMap ∘ₗ p.subtype)
      fun x y h ↦ Subtype.ext (hf x.property y.property h)
    rw [LinearMap.rTensor_comp_apply, ht, LinearMap.rTensor_tmul]
    rw [Comodule.mem_fixedSubcomodule, ← f.map_coact_apply] at hfm
    simpa [LinearMap.rTensor_def] using hfm
  rw [Comodule.mem_fixedSubcomodule, ← ht, ht', LinearMap.rTensor_tmul, Submodule.subtype_apply]

/-- An injective comodule morphism reflects invariant vectors when the coalgebra is flat. -/
theorem mem_fixedSubcomodule_iff_of_injective (f : Hom R C M N)
    (hf : Function.Injective f) (m : M) :
    f m ∈ fixedSubcomodule R C N ↔ m ∈ fixedSubcomodule R C M :=
  f.mem_fixedSubcomodule_iff_of_injective_rTensor
    (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf) m

/-- Let `f : M → N` and `g : M → P` be comodule morphisms over a flat coalgebra such that
`f x = f y` implies `g x = g y`. If `f m` is invariant, then so is `g m`. The map `f` need not be
surjective, so `g` need not factor through `f` as a comodule morphism. -/
theorem mem_fixedSubcomodule_of_factorsThrough {P : Type*} [AddCommMonoid P] [Module R P]
    [Comodule R C P] (f : Hom R C M N) (g : Hom R C M P) (h : Function.FactorsThrough g f) {m : M}
    (hm : f m ∈ fixedSubcomodule R C N) : g m ∈ fixedSubcomodule R C P := by
  -- `g` factors through the map `r` from `M` onto the range of `f`, and `r m` is invariant.
  let r := f.codRestrict f.range f.mem_range_self
  have hr : Function.Surjective r := fun ⟨_, hn⟩ ↦
    (Comodule.Hom.mem_range.1 hn).imp fun _ hx ↦ Subtype.ext (by simpa [r] using hx)
  have hrm : r m ∈ fixedSubcomodule R C f.range :=
    (f.range.subtype.mem_fixedSubcomodule_iff_of_injective f.range.subtype_injective _).1
      (by simpa [r] using hm)
  have hgr (x y : M) (hxy : r x = r y) : g x = g y :=
    h (by simpa [r] using congrArg Subtype.val hxy)
  simpa using (g.descOfSurjective r hr hgr).mem_fixedSubcomodule hrm

end TauCeti.Comodule.Hom
