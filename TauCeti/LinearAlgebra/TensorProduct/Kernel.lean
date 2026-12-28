/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Kernels after extension of scalars

Mathlib's `Submodule.baseChange` extends a submodule of `M` to an `A`-submodule of `A ⊗[R] M`,
and `LinearMap.baseChange` extends a linear map.  For a general map the two constructions satisfy
only the containment `(ker f).baseChange A ≤ ker (f.baseChange A)`; it is an equality when `A` is
flat over `R`. This file records that case and two cases in which it is an equality for an
arbitrary coefficient algebra, flat or not: the kernel of a *surjective* map, and more generally
the kernel of a map whose cokernel `N ⧸ range f` is flat.

The first is the form wanted when the map is a quotient map, where the kernel of the extension is
to be identified with the extension of the submodule quotiented by. The second is the form wanted
for a kernel that should commute with every base change, such as the ring of invariants
`B^G = ker (b ↦ (g • b - b)_g)` of a finite group acting on an algebra `B` over a Dedekind domain,
where flatness of the cokernel is its torsion-freeness.

## Main results

* `LinearMap.ker_baseChange_of_flat`: over a flat coefficient algebra, the kernel of an extended
  linear map is the extension of its kernel.
* `LinearMap.ker_baseChange_of_surjective`: **for a surjective map the kernel of an extended
  linear map is the extension of its kernel**, with no hypothesis on the coefficient algebra.
* `LinearMap.ker_baseChange_of_flat_quotient_range`: the same for a map with flat cokernel.
* `LinearMap.baseChange_mem_ideal_smul_top_of_eq_zero`: if a linear map sends the kernel of a
  surjection into the multiples of an ideal, the same bound holds after base change.
* `Submodule.ker_baseChange_mkQ_prod_mkQ`: the kernel of `A ⊗ M → A ⊗ (M ⧸ M₁ × M ⧸ M₂)` is the
  intersection of `A ⊗ M₁` and `A ⊗ M₂` inside `A ⊗ M`.
* `Submodule.baseChange_inf_of_flat`: over a flat coefficient algebra, extension of scalars commutes
  with intersections of submodules.
* `Submodule.baseChange_iInf_of_flat`: the same for finite intersections.
* `Submodule.baseChange_iInf_of_free`: over a free coefficient algebra, the same for arbitrary
  intersections.
* `Submodule.baseChange_comap_of_flat`: over a flat coefficient algebra, extension of scalars
  commutes with preimages of submodules under linear maps.
* `LinearMap.injective_baseChange_subtype_ker_of_flat`: for a surjection onto a flat module, the
  inclusion of the kernel stays injective after every extension of scalars.
* `LinearMap.subsingleton_tensorProduct_ker`: if moreover the extended surjection is injective, the
  extension of its kernel vanishes.
* `LinearMap.surjective_baseChange_codRestrict_ker`: for a surjection `M → N` onto a flat module and
  a map `L → M` landing in its kernel, if `L → M → N` becomes exact in the middle after extension
  of scalars, then the extension of `L` maps onto the extension of the kernel of `M → N`.
* `TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero`: over a flat coefficient
  module, if the common zeros in `Q` of finitely many linear maps lie in `P`, then the same holds
  after tensoring.
* `LinearMap.finite_tensorProduct_ker`: over a flat coefficient algebra, the scalar extension of
  the kernel of a surjection is finite if the extended source is finite and the extended target is
  finitely presented.
* `LinearMap.finite_ker_baseChange`: over a field, the kernel of a scalar-extended linear map from
  a finite-dimensional space is finitely generated over any coefficient algebra.

## References

* [N. Bourbaki, *Algebra I, Chapters 1-3*][bourbaki1989], Chapter II, §3, n°6, for the exactness
  properties of the tensor product.

`LinearMap.baseChange_mem_ideal_smul_top_of_eq_zero` is adapted from
`New.Period.baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of the community Riemann Hypothesis repository
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TensorProduct

namespace LinearMap

universe u v w x

variable {R : Type u} (A : Type v) {M : Type w} {N : Type x}
variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [Ring A] [Algebra R A]

/-- Over a flat coefficient algebra, extension of scalars commutes with kernels. -/
theorem ker_baseChange_of_flat [Module.Flat R A] (f : M →ₗ[R] N) :
    ker (f.baseChange A) = (ker f).baseChange A := by
  have h : Function.Exact ((ker f).subtype.baseChange A) (f.baseChange A) := by
    simpa only [baseChange_eq_lTensor] using
      Module.Flat.lTensor_exact A f.exact_subtype_ker_map
  exact h.linearMap_ker_eq

/-- **Extension of scalars commutes with the kernel of a surjective map**, with no hypothesis on
the coefficient algebra.  Dropping surjectivity, the same equality holds when `A` is flat over
`R`, which is `LinearMap.ker_baseChange_of_flat`. -/
theorem ker_baseChange_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ker (f.baseChange A) = (ker f).baseChange A :=
  have h : Function.Exact ((ker f).subtype.baseChange A) (f.baseChange A) :=
    lTensor_exact A f.exact_subtype_ker_map hf
  h.linearMap_ker_eq

variable {A} in
/-- Let `π : M → U` be surjective and let `q : M → N` send `ker π` into `I N`. Then the base change
of `q` to `A` sends the kernel of the base change of `π` into `I (A ⊗[R] N)`, with no flatness
hypothesis on `A`. -/
theorem baseChange_mem_ideal_smul_top_of_eq_zero {U : Type*} [AddCommGroup U] [Module R U]
    (q : M →ₗ[R] N) (π : M →ₗ[R] U) (hπ : Function.Surjective π) (I : Ideal R)
    (hker : ∀ z, π z = 0 → q z ∈ I • (⊤ : Submodule R N))
    {x : A ⊗[R] M} (hx : π.baseChange A x = 0) :
    q.baseChange A x ∈ I • (⊤ : Submodule R (A ⊗[R] N)) := by
  rw [baseChange_eq_lTensor] at hx ⊢
  have hxker : x ∈ range ((ker π).subtype.lTensor A) :=
    (lTensor_exact A π.exact_subtype_ker_map hπ x).1 hx
  have hI : I.map (algebraMap R R) ≤ I := by rw [Algebra.algebraMap_self, Ideal.map_id]
  -- With every scalar ring equal to `R`, the heterobasic `AlgebraTensorModule.lTensor` agrees with
  -- `LinearMap.lTensor A` by definition (`AlgebraTensorModule.coe_lTensor`), and so does
  -- `restrictScalars R` with the identity (`LinearMap.restrictScalars_self`), for `q` and for the
  -- inclusions of `ker π` and `I N`.
  exact AlgebraTensorModule.range_lTensor_subtype_smul_top_le (S := R) (J := I) hI
    (AlgebraTensorModule.range_lTensor_subtype_le_comap R R A hker hxker)

/-- **Extension of scalars commutes with the kernel of a map with flat cokernel**, with no
hypothesis on the coefficient algebra. This generalizes `LinearMap.ker_baseChange_of_surjective`,
the case of zero cokernel. Over a Dedekind domain, for instance a principal ideal domain, a module
is flat if and only if it is torsion-free, so the hypothesis is then that `N ⧸ range f` is
torsion-free. -/
theorem ker_baseChange_of_flat_quotient_range (f : M →ₗ[R] N) [Module.Flat R (N ⧸ range f)] :
    ker (f.baseChange A) = (ker f).baseChange A := by
  -- `f` factors as the surjection `M → range f` followed by the inclusion `range f → N`, which
  -- stays injective after extending scalars because its cokernel is flat.
  have hinj : Function.Injective ((range f).subtype.baseChange A) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_injective_of_exact_of_flat _ (range f).mkQ_surjective _
      (range f).injective_subtype (exact_subtype_mkQ _) A
  rw [← f.subtype_comp_rangeRestrict, baseChange_comp, ker_comp_of_ker_eq_bot _ (ker_eq_bot.2 hinj),
    ker_baseChange_of_surjective A _ f.surjective_rangeRestrict, ker_comp_of_ker_eq_bot _
      (range f).ker_subtype]

/-- **The kernel of a surjection onto a flat module is universally injective**: its inclusion stays
injective after extension of scalars to an arbitrary coefficient algebra. -/
theorem injective_baseChange_subtype_ker_of_flat [Module.Flat R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) : Function.Injective ((ker f).subtype.baseChange A) := by
  rw [baseChange_eq_lTensor]
  exact lTensor_injective_of_exact_of_flat f hf _ (ker f).injective_subtype
    f.exact_subtype_ker_map A

variable {A} in
/-- If a surjection onto a flat module becomes injective after extension of scalars, then the
extension of its kernel vanishes. -/
theorem subsingleton_tensorProduct_ker [Module.Flat R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) (hA : Function.Injective (f.baseChange A)) :
    Subsingleton (A ⊗[R] ker f) := by
  rw [baseChange_eq_lTensor] at hA
  have := Submodule.subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr hA)
  exact (f.kerLTensorEquivOfSurjective hf A).symm.toEquiv.subsingleton

variable {A} in
/-- Let `g : L → M` land in the kernel of a surjection `f : M → N` onto a flat module. If the
extension of `L → M → N` is exact in the middle, then the extension of `L` maps onto the extension
of the kernel of `f`. -/
theorem surjective_baseChange_codRestrict_ker {L : Type*} [AddCommGroup L] [Module R L]
    [Module.Flat R N] {g : L →ₗ[R] M} {f : M →ₗ[R] N} (hfg : ∀ x, g x ∈ ker f)
    (hf : Function.Surjective f) (hA : Function.Exact (g.baseChange A) (f.baseChange A)) :
    Function.Surjective ((g.codRestrict (ker f) hfg).baseChange A) := by
  intro y
  have hy : f.baseChange A ((ker f).subtype.baseChange A y) = 0 := by
    rw [← comp_apply, ← baseChange_comp, f.comp_ker_subtype, baseChange_zero, LinearMap.zero_apply]
  obtain ⟨x, hx⟩ := (hA _).mp hy
  refine ⟨x, injective_baseChange_subtype_ker_of_flat A hf ?_⟩
  rwa [← comp_apply, ← baseChange_comp, subtype_comp_codRestrict]

/-- For a flat scalar extension, the extended kernel of a surjection is finite whenever the
extended source is finite and the extended target is finitely presented. -/
theorem finite_tensorProduct_ker {S : Type*} [Ring S] [Algebra R S] [Module.Flat R S]
    [Module.Finite S (S ⊗[R] M)] [Module.FinitePresentation S (S ⊗[R] N)]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : Module.Finite S (S ⊗[R] ker f) := by
  have hfg := Module.FinitePresentation.fg_ker (f.baseChange S) (f.baseChange_surjective S hf)
  rw [ker_baseChange_of_flat] at hfg
  have : Module.Finite S ((ker f).baseChange S) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv (Submodule.toBaseChange.toLinearEquiv S (ker f)).symm

/-- Over a field, the kernel of a scalar-extended linear map from a finite-dimensional space is
finitely generated over any coefficient algebra. -/
theorem finite_ker_baseChange {F A M N : Type*} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module.Finite F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) : Module.Finite A (ker (f.baseChange A)) := by
  let _ : Module.Free F (N ⧸ range f) := Module.Free.of_divisionRing F _
  let _ : Module.Flat F (N ⧸ range f) := Module.Flat.of_free
  rw [ker_baseChange_of_flat_quotient_range A f, Submodule.baseChange]
  exact Module.Finite.range ((ker f).subtype.baseChange A)

end LinearMap

namespace Submodule

variable {R : Type*} (A : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Ring A]
  [Algebra R A] (M₁ M₂ : Submodule R M)

/-- The kernel of the extension of scalars of `M → M ⧸ M₁ × M ⧸ M₂` is the intersection of the
extensions of `M₁` and `M₂`. -/
theorem ker_baseChange_mkQ_prod_mkQ :
    LinearMap.ker ((M₁.mkQ.prod M₂.mkQ).baseChange A) = M₁.baseChange A ⊓ M₂.baseChange A := by
  have h : (TensorProduct.prodRight R A A (M ⧸ M₁) (M ⧸ M₂)).toLinearMap ∘ₗ
      (M₁.mkQ.prod M₂.mkQ).baseChange A = (M₁.mkQ.baseChange A).prod (M₂.mkQ.baseChange A) := by
    ext x <;> simp
  rw [← LinearEquiv.ker_comp (TensorProduct.prodRight R A A (M ⧸ M₁) (M ⧸ M₂)), h,
    LinearMap.ker_prod, LinearMap.ker_baseChange_of_surjective A _ M₁.mkQ_surjective,
    LinearMap.ker_baseChange_of_surjective A _ M₂.mkQ_surjective, ker_mkQ, ker_mkQ]

/-- Over a flat coefficient algebra, extension of scalars commutes with intersections of
submodules: `A ⊗ (M₁ ⊓ M₂) = A ⊗ M₁ ⊓ A ⊗ M₂` inside `A ⊗[R] M`. -/
theorem baseChange_inf_of_flat [Module.Flat R A] :
    (M₁ ⊓ M₂).baseChange A = M₁.baseChange A ⊓ M₂.baseChange A := by
  rw [← ker_baseChange_mkQ_prod_mkQ, LinearMap.ker_baseChange_of_flat, LinearMap.ker_prod,
    ker_mkQ, ker_mkQ]

/-- Over a flat coefficient algebra, extension of scalars commutes with finite intersections of
submodules: `A ⊗ ⋂ᵢ Mᵢ = ⋂ᵢ A ⊗ Mᵢ` inside `A ⊗[R] M` for a finite family `Mᵢ`. -/
theorem baseChange_iInf_of_flat [Module.Flat R A] {ι : Type*} [Finite ι]
    (p : ι → Submodule R M) : (⨅ i, p i).baseChange A = ⨅ i, (p i).baseChange A := by
  have := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.inf_cons, Finset.inf_cons, baseChange_inf_of_flat, ih]

/-- Over a free coefficient algebra, for example over any algebra over a field, extension of scalars
commutes with arbitrary intersections of submodules: `A ⊗ ⋂ᵢ Mᵢ = ⋂ᵢ A ⊗ Mᵢ` inside `A ⊗[R] M`. For
infinite families flatness is not enough: in `ℤ`, extended to `ℚ`, the submodules `n ℤ` with `n ≠ 0`
have intersection zero, while each of them extends to all of `ℚ`. -/
theorem baseChange_iInf_of_free [Module.Free R A] {ι : Sort*} (p : ι → Submodule R M) :
    (⨅ i, p i).baseChange A = ⨅ i, (p i).baseChange A := by
  refine le_antisymm (le_iInf fun i ↦ baseChange_mono A (iInf_le p i)) fun x hx ↦ ?_
  let b := Module.Free.chooseBasis R A
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  -- the coordinates of `x` in the basis `b` lie in every `p i`, since their classes vanish
  have hc (j) : c j ∈ ⨅ i, p i := by
    refine (mem_iInf p).mpr fun i ↦ ?_
    have h := (mem_iInf _).mp hx i
    rw [← (p i).ker_mkQ, ← LinearMap.ker_baseChange_of_flat, LinearMap.mem_ker,
      map_finsuppSum] at h
    simp only [LinearMap.baseChange_tmul] at h
    have h0 := TensorProduct.sum_tmul_basis_left_eq_zero b (c.mapRange (p i).mkQ (map_zero _))
      (by rwa [Finsupp.sum_mapRange_index (by simp)])
    rw [← (p i).ker_mkQ]
    simpa using DFunLike.congr_fun h0 j
  exact sum_mem fun j _ ↦ tmul_mem_baseChange_of_mem _ (hc j)

/-- Flat base change commutes with the preimage of a submodule under a linear map. -/
@[simp]
theorem baseChange_comap_of_flat {N : Type*} [AddCommGroup N] [Module R N] [Module.Flat R A]
    (Q : Submodule R N) (f : M →ₗ[R] N) :
    (Q.comap f).baseChange A = (Q.baseChange A).comap (f.baseChange A) := by
  -- A preimage is the kernel of the composite with the quotient map.
  have hQ : LinearMap.ker (Q.mkQ.baseChange A) = Q.baseChange A := by
    rw [LinearMap.ker_baseChange_of_surjective A _ Q.mkQ_surjective, ker_mkQ]
  rw [← hQ, ← LinearMap.ker_comp, ← LinearMap.baseChange_comp, LinearMap.ker_baseChange_of_flat,
    LinearMap.ker_comp, ker_mkQ]

end Submodule

namespace TensorProduct

/-- **Vectors cut out by finitely many linear maps, after flat extension.** Suppose that a vector of
the submodule `Q` lies in `P` as soon as it is killed by every map of a finite family `f`. Then the
same holds after tensoring with a flat module `M`: a vector in the range of `M ⊗ Q` that is killed
by every `M ⊗ f i` lies in the range of `M ⊗ P`. For coefficients in an algebra this also follows
from `Submodule.baseChange_iInf_of_flat`; here `M` is only a module. -/
theorem mem_range_lTensor_subtype_of_forall_lTensor_eq_zero {R M N ι : Type*} {N' : ι → Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M] [AddCommGroup N] [Module R N]
    [∀ i, AddCommGroup (N' i)] [∀ i, Module R (N' i)] [Finite ι] (f : ∀ i, N →ₗ[R] N' i)
    {P Q : Submodule R N} (hP : ∀ v ∈ Q, (∀ i, f i v = 0) → v ∈ P) {x : M ⊗[R] N}
    (hxQ : x ∈ LinearMap.range (Q.subtype.lTensor M)) (hx : ∀ i, (f i).lTensor M x = 0) :
    x ∈ LinearMap.range (P.subtype.lTensor M) := by
  obtain ⟨y, rfl⟩ := hxQ
  -- The vectors of `Q` killed by `f` are the kernel of `g`, and flatness preserves kernels.
  let g : Q →ₗ[R] ∀ i, N' i := LinearMap.pi fun i ↦ f i ∘ₗ Q.subtype
  have hy : g.lTensor M y = 0 := by
    rw [← zero_tmul M (0 : ∀ i, N' i), lTensor_pi_eq_tmul_iff]
    intro i
    rw [LinearMap.lTensor_comp_apply, hx i, zero_tmul]
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact M g.exact_subtype_ker_map y).1 hy
  have hker (v : LinearMap.ker g) : (Q.subtype ∘ₗ (LinearMap.ker g).subtype) v ∈ P :=
    hP _ v.val.property fun i ↦ by
      simpa [g] using congrFun (LinearMap.mem_ker.1 v.property) i
  refine ⟨(LinearMap.codRestrict P _ hker).lTensor M z, ?_⟩
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
    LinearMap.subtype_comp_codRestrict]

end TensorProduct
