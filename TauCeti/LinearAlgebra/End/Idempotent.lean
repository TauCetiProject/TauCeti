/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.Algebra.Ring.Idempotent.Units
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Projection.IdealSMul

/-!
# Idempotent endomorphisms and idempotents in a finrank-one ring

Two idempotent endomorphisms `P` and `Q` of a module with `P * Q = 0` and `Q * P = 0` split the
range of their sum: the range of `P + Q` is the sum of the ranges of `P` and `Q`, and these ranges
are independent. This is how ranks of spectral projections add over disjoint parts of the
spectrum. An idempotent corestricted to its range is the identity on that range.

If the two composites of linear maps `x : M → N` and `y : N → M` are idempotent, then `x` and `y`
restrict to mutually inverse isomorphisms between their ranges
(`LinearMap.IsIdempotentElem.rangeEquivOfCompEq`).

Idempotents intertwined by the maps of an exact sequence `N → M → P` cut out an exact sequence of
ranges and an exact sequence of kernels: the range (respectively kernel) of the idempotent on `M`
meets the kernel of `M → P` exactly in the image of the range (respectively kernel) of the
idempotent on `N`. This is how a natural projector, such as Hida's ordinary projector, is shown to
be an exact functor. Since a surjection intertwining two endomorphisms identifies a quotient of
the first range with the second (`LinearMap.quotEquivOfComp`), reducing the range of an idempotent
modulo an ideal `J` gives the range of the induced endomorphism modulo `J`.

Two idempotent endomorphisms `e` and `f` such that `f e f - f` and `e f e - e` are nilpotent have
isomorphic ranges: `e` maps the range of `f` bijectively onto the range of `e`. This holds, for
instance, when `e - f` lies in a nilpotent two-sided ideal of a subring of `Module.End R M`
containing `e` and `f`, since `f e f - f = f (e - f) f` and `e f e - e = -e (e - f) e`. So a basis
of the range of `f` is carried by `e` to a basis of the range of `e`. This is how a basis of the
image of a graded idempotent is lifted from its reduction modulo positive degrees: there `f` is
the degree-zero part of `e`, and `e` keeps whatever homogeneity the basis of the range of `f` has.

Two idempotent endomorphisms of a finite-dimensional vector space whose ranges have the same
dimension are conjugate (`Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem`): a basis
adapted to the decomposition of the space as range plus kernel of one is carried to such a basis
for the other.

For an idempotent endomorphism `p` of a vector space, other than `0` and `1`, the automorphisms that
are a nonzero scalar `t` on the range and the identity on the kernel form a torus of the general
linear group (`IsIdempotentElem.torus`) that meets the centre only in the identity: for `t ≠ 1`
such an automorphism does not commute with the transvections from the kernel to the range.

The generalized `0`-eigenspace of an idempotent endomorphism is its kernel, since `f ^ 2 = f`. So
the dimension of the kernel of an idempotent of a finite-dimensional vector space is the
multiplicity of `0` as a root of its characteristic polynomial. This is how the dimension of the
kernel of an idempotent over `ZMod p` is read off from an integral lift of its matrix: the
characteristic polynomial is compatible with reducing coefficients modulo `p`, while the dimension
of a kernel is not.

Finally, idempotents in a general ring: a ring of finrank one over a division ring, with the
scalar action forming a scalar tower over its own multiplication, has only the trivial
idempotents `0` and `1`, since every element is a scalar multiple of `1`. This feeds the
semisimple-to-simple criterion in `TauCeti.RingTheory.SimpleModule.Endomorphism`, where it is
applied to endomorphism rings.

## Main results

* `IsIdempotentElem.ker_sub`: two idempotents agree precisely on the sum of their common
  range and their common kernel.
* `IsIdempotentElem.disjoint_range_of_mul_eq_zero`: if `P` is idempotent and `P * Q = 0`, the
  ranges of `P` and `Q` meet only in `0`.
* `IsIdempotentElem.range_add_of_mul_eq_zero`: if `P` and `Q` are idempotent with `Q * P = 0` and
  `P * Q = 0`, the range of `P + Q` is the sum of their ranges.
* `IsIdempotentElem.torus_mem_center_iff`: for an idempotent endomorphism other than `0` and `1`,
  only the identity of its torus is central.
* `LinearMap.IsIdempotentElem.map_range_of_exact`, `LinearMap.IsIdempotentElem.map_ker_of_exact`,
  `LinearMap.IsIdempotentElem.map_ker_of_surjective`: exactness of the ranges and of the kernels of
  idempotents intertwined along an exact sequence.
* `LinearMap.IsIdempotentElem.quotSMulTopEquiv`: for an idempotent `e` and an ideal `J`, reduction
  modulo `J` identifies `range e ⧸ J • range e` with the range of the induced endomorphism of
  `M ⧸ J • M`.
* `LinearMap.IsIdempotentElem.bijOn_range_of_isNilpotent`: if `e` and `f` are idempotent with
  `f e f - f` and `e f e - e` nilpotent, `e` is a bijection from `range f` onto `range e`.
* `LinearMap.IsIdempotentElem.rangeEquivOfCompEq`: if `y ∘ x` and `x ∘ y` are idempotent, `x`
  restricts to an isomorphism between their ranges.
* `LinearMap.IsIdempotentElem.rangeRestrict_coe`,
  `LinearMap.IsIdempotentElem.rangeRestrict_apply_self`: an idempotent corestricted to its range
  fixes its range and absorbs itself, `p.rangeRestrict (p y) = p.rangeRestrict y`.
* `Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem`: idempotent endomorphisms of a
  finite-dimensional vector space with ranges of equal dimension are conjugate.
* `Module.End.maxGenEigenspace_zero_eq_ker_of_isIdempotentElem`: the generalized `0`-eigenspace
  of an idempotent endomorphism is its kernel, so the dimension of the kernel is the multiplicity
  of `0` as a root of the characteristic polynomial (`LinearMap.finrank_maxGenEigenspace_eq`).
* `TauCeti.eq_zero_or_eq_one_of_finrank_eq_one_of_isIdempotentElem`: a ring that is
  one-dimensional over a division ring acting on it by a scalar tower has no idempotents other
  than `0` and `1`, since every element is a scalar multiple of the identity and a scalar
  idempotent in a division ring is `0` or `1`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, second edition, Graduate Texts in
  Mathematics 131, Springer (2001), §21, for idempotents that agree modulo a nil ideal.
-/

public section

namespace IsIdempotentElem

open LinearMap in
/-- The kernel of the difference of two idempotents is the sum of the intersections of
their ranges and their kernels. The idempotents need not commute. -/
theorem ker_sub {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {P Q : Module.End R M} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    ker (P - Q) = (range P ⊓ range Q) ⊔ (ker P ⊓ ker Q) := by
  ext x
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero, Submodule.mem_sup]
  constructor
  · intro h
    refine ⟨P x, ⟨mem_range_self P x, ⟨x, h.symm⟩⟩, x - P x, ?_, add_sub_cancel _ _⟩
    rw [hP.ker_eq_range, hQ.ker_eq_range]
    exact ⟨⟨x, rfl⟩, ⟨x, congrArg (x - ·) h.symm⟩⟩
  · rintro ⟨a, ⟨haP, haQ⟩, b, ⟨hbP, hbQ⟩, rfl⟩
    rw [map_add, map_add, hP.mem_range_iff.mp haP, hQ.mem_range_iff.mp haQ,
      mem_ker.mp hbP, mem_ker.mp hbQ]

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {P Q : Module.End R M}

/-- If `P` is idempotent and `P * Q = 0`, the ranges of `P` and `Q` meet only in `0`. -/
theorem disjoint_range_of_mul_eq_zero (hP : IsIdempotentElem P) (hPQ : P * Q = 0) :
    Disjoint (LinearMap.range P) (LinearMap.range Q) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
  have h₁ : P (Q w) = 0 := congr($hPQ w)
  have h₂ : P (P v) = P v := congr($hP v)
  rw [← h₂, ← hw, h₁]

/-- If `P` and `Q` are idempotent with `Q * P = 0` and `P * Q = 0`, the range of `P + Q` is the
sum of the ranges of `P` and `Q`. -/
theorem range_add_of_mul_eq_zero (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hQP : Q * P = 0) (hPQ : P * Q = 0) :
    LinearMap.range (P + Q) = LinearMap.range P ⊔ LinearMap.range Q := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨P v, ?_⟩
    have h₁ : P (P v) = P v := congr($hP v)
    have h₂ : Q (P v) = 0 := congr($hQP v)
    simp [h₁, h₂]
  · rintro _ ⟨v, rfl⟩
    refine ⟨Q v, ?_⟩
    have h₁ : Q (Q v) = Q v := congr($hQ v)
    have h₂ : P (Q v) = 0 := congr($hPQ v)
    simp [h₁, h₂]

open LinearMap Subgroup in
/-- If the idempotent endomorphism `p` of a vector space is neither zero nor the identity, then only
the identity of its torus is central: the other elements do not commute with a transvection from the
kernel to the range. -/
theorem torus_mem_center_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {p : Module.End k V} (hp : IsIdempotentElem p) (h0 : p ≠ 0) (h1 : p ≠ 1) {t : kˣ} :
    hp.torus t ∈ center (Module.End k V)ˣ ↔ t = 1 := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ by rw [ht, map_one]; exact one_mem _⟩
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp h0
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp h1
  have hv' : v ∉ range p := fun h ↦ hv ((LinearMap.IsIdempotentElem.mem_range_iff hp).mp h)
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hv'
  have hfp (x : V) : f (p x) = 0 := mem_ker.mp (hf (mem_range_self p x))
  have hpp : p (p u) = p u :=
    (LinearMap.IsIdempotentElem.mem_range_iff hp).mp (mem_range_self p u)
  let τ := GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection (hfp u))
  have hτ (x : V) : τ.val x = x + f x • p u := by
    rw [GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.transvection.apply]
  have h : τ.val ((hp.torus t).val v) = (hp.torus t).val (τ.val v) := by
    simpa only [Units.val_mul, mul_apply_eq_comp] using
      LinearMap.congr_fun (congrArg Units.val (mem_center_iff.mp ht τ)) v
  simp only [hτ, val_torus, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, map_add, map_smul, map_sub, hfp, hpp, smul_zero, sub_zero, zero_add] at h
  have key : ((t : k) - 1) • f v • p u = 0 := by
    rw [← sub_eq_zero.mpr h.symm]
    module
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp key).resolve_right (smul_ne_zero hfv hu)))

end IsIdempotentElem

namespace LinearMap.IsIdempotentElem

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {p : M →ₗ[R] M}

/-- An idempotent `p` corestricted to its range fixes the elements of its range. -/
theorem rangeRestrict_coe (hp : IsIdempotentElem p) (y : LinearMap.range p) :
    p.rangeRestrict y = y :=
  -- `IsProj.codRestrict` of `p` onto its range is `p.rangeRestrict` up to proof irrelevance.
  (isProj_range p hp).codRestrict_apply_cod y

/-- An idempotent `p` corestricted to its range does not change when precomposed with `p`. -/
theorem rangeRestrict_apply_self (hp : IsIdempotentElem p) (y : M) :
    p.rangeRestrict (p y) = p.rangeRestrict y := by
  ext
  rw [LinearMap.codRestrict_apply, LinearMap.codRestrict_apply, ← mul_apply_eq_comp, hp.eq]

/-- **Ranges of the two composites of a pair of maps.** Let `x : M → N` and `y : N → M` be linear
maps for which `y ∘ x = e` and `x ∘ y = f` are both idempotent. Then `x` restricts to an isomorphism
from the range of `e` onto the range of `f`, whose inverse is the restriction of `y`. -/
def rangeEquivOfCompEq {N : Type*} [AddCommMonoid N] [Module R N] {x : M →ₗ[R] N} {y : N →ₗ[R] M}
    {e : Module.End R M} {f : Module.End R N} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hyx : y ∘ₗ x = e) (hxy : x ∘ₗ y = f) : LinearMap.range e ≃ₗ[R] LinearMap.range f :=
  .ofLinearMap
    (x.restrict fun m hm ↦ by
      obtain ⟨m, rfl⟩ := hm
      exact ⟨x m, by simp [← hyx, ← hxy]⟩)
    (y.restrict fun n hn ↦ by
      obtain ⟨n, rfl⟩ := hn
      exact ⟨y n, by simp [← hyx, ← hxy]⟩)
    (LinearMap.ext fun n ↦ Subtype.ext <| by
      simpa [← hxy] using (LinearMap.IsIdempotentElem.mem_range_iff hf).1 n.property)
    (LinearMap.ext fun m ↦ Subtype.ext <| by
      simpa [← hyx] using (LinearMap.IsIdempotentElem.mem_range_iff he).1 m.property)

@[simp]
theorem coe_rangeEquivOfCompEq_apply {N : Type*} [AddCommMonoid N] [Module R N] {x : M →ₗ[R] N}
    {y : N →ₗ[R] M} {e : Module.End R M} {f : Module.End R N} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hyx : y ∘ₗ x = e) (hxy : x ∘ₗ y = f) (m : LinearMap.range e) :
    (rangeEquivOfCompEq he hf hyx hxy m : N) = x m := (rfl)

@[simp]
theorem rangeEquivOfCompEq_symm {N : Type*} [AddCommMonoid N] [Module R N] {x : M →ₗ[R] N}
    {y : N →ₗ[R] M} {e : Module.End R M} {f : Module.End R N} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hyx : y ∘ₗ x = e) (hxy : x ∘ₗ y = f) :
    (rangeEquivOfCompEq he hf hyx hxy).symm = rangeEquivOfCompEq hf he hxy hyx := (rfl)

end LinearMap.IsIdempotentElem

/-! ### Idempotents intertwined along an exact sequence -/

namespace LinearMap.IsIdempotentElem

section Semiring

variable {R N M P : Type*} [Semiring R] [AddCommMonoid N] [Module R N] [AddCommMonoid M]
  [Module R M] [AddCommMonoid P] [Module R P] {e' : Module.End R N} {e : Module.End R M}
  {f : N →ₗ[R] M} {g : M →ₗ[R] P}

/-- Let `N → M → P` be exact and let `f : N → M` intertwine an endomorphism `e'` of `N` with an
idempotent `e` of `M`. The vectors of the range of `e` killed by `g` are exactly the images under
`f` of the range of `e'`. -/
theorem map_range_of_exact (he : IsIdempotentElem e) (hfg : Function.Exact f g)
    (hf : e ∘ₗ f = f ∘ₗ e') : (range e').map f = ker g ⊓ range e := by
  refine le_antisymm (le_inf ?_ ?_) fun x ⟨hxg, hxe⟩ ↦ ?_
  · rintro _ ⟨y, -, rfl⟩
    exact hfg.apply_apply_eq_zero y
  · exact Submodule.map_le_iff_le_comap.2 (range_le_comap_range_of_comp_eq hf.symm)
  · obtain ⟨y, rfl⟩ := (hfg x).mp hxg
    exact ⟨e' y, mem_range_self e' y,
      (LinearMap.congr_fun hf y).symm.trans ((mem_range_iff he).mp hxe)⟩

end Semiring

section AddCommGroup

variable {R N M P : Type*} [Semiring R] [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] {e' : Module.End R N} {e : Module.End R M}
  {e'' : Module.End R P} {f : N →ₗ[R] M} {g : M →ₗ[R] P}

/-- Let `N → M → P` be exact and let `f : N → M` intertwine an idempotent `e'` of `N` with an
endomorphism `e` of `M`. The vectors of the kernel of `e` killed by `g` are exactly the images
under `f` of the kernel of `e'`. -/
theorem map_ker_of_exact (he' : IsIdempotentElem e') (hfg : Function.Exact f g)
    (hf : e ∘ₗ f = f ∘ₗ e') : (ker e').map f = ker g ⊓ ker e := by
  refine le_antisymm (le_inf ?_ ?_) fun x ⟨hxg, hxe⟩ ↦ ?_
  · rintro _ ⟨y, -, rfl⟩
    exact hfg.apply_apply_eq_zero y
  · exact Submodule.map_le_iff_le_comap.2 fun _ ↦ map_mem_ker_of_comp_eq f hf.symm
  · obtain ⟨y, rfl⟩ := (hfg x).mp hxg
    have hy : e (f y) = f (e' y) := LinearMap.congr_fun hf y
    refine ⟨y - e' y, ?_, ?_⟩
    · simpa [sub_eq_zero] using (LinearMap.congr_fun he'.eq y).symm
    · simp [← hy, mem_ker.mp hxe]

/-- A surjection `g : M → P` intertwining an idempotent `e` of `M` with an endomorphism `e''` of
`P` maps the kernel of `e` onto the kernel of `e''`. -/
theorem map_ker_of_surjective (he : IsIdempotentElem e) (hg : Function.Surjective g)
    (h : e'' ∘ₗ g = g ∘ₗ e) : (ker e).map g = ker e'' := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ ↦ map_mem_ker_of_comp_eq g h.symm)
    fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := hg z
  have hy : e'' (g y) = g (e y) := LinearMap.congr_fun h y
  refine ⟨y - e y, ?_, ?_⟩
  · simpa [sub_eq_zero] using (LinearMap.congr_fun he.eq y).symm
  · simp [← hy, mem_ker.mp hz]

end AddCommGroup

end LinearMap.IsIdempotentElem

namespace LinearMap.IsIdempotentElem

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {e : Module.End R M}
  {J : Ideal R} {e'' : Module.End R (M ⧸ (J • ⊤ : Submodule R M))}

/-- **Reduction of the range of an idempotent modulo an ideal.** Let `e` be an idempotent
endomorphism of `M` and `J` an ideal of `R`, and let `e''` be an endomorphism of `M ⧸ J • M`
intertwined with `e` by reduction modulo `J`. Then reduction modulo `J` identifies
`range e ⧸ J • range e` with the range of `e''`. This is `LinearMap.quotEquivOfComp`, since the
direct summand `range e` meets `J • M` in `J • range e`
(`LinearMap.IsProj.smul_top_inf_eq_smul`). -/
noncomputable def quotSMulTopEquiv (he : IsIdempotentElem e)
    (h : e'' ∘ₗ (J • ⊤ : Submodule R M).mkQ = (J • ⊤ : Submodule R M).mkQ ∘ₗ e) :
    (range e ⧸ (J • ⊤ : Submodule R (range e))) ≃ₗ[R] range e'' :=
  (Submodule.quotEquivOfEq _ _ (by
    refine Submodule.map_injective_of_injective (range e).injective_subtype ?_
    rw [Submodule.ker_mkQ, Submodule.map_comap_subtype, Submodule.map_smul'',
      Submodule.map_subtype_top, inf_comm, (isProj_range e he).smul_top_inf_eq_smul J])).trans
    (quotEquivOfComp (Submodule.mkQ_surjective _) h)

/-- The equivalence `LinearMap.IsIdempotentElem.quotSMulTopEquiv` sends the class of `x` in the
range of `e` to the class of `x` modulo `J • ⊤`. -/
@[simp]
theorem coe_quotSMulTopEquiv_mk (he : IsIdempotentElem e)
    (h : e'' ∘ₗ (J • ⊤ : Submodule R M).mkQ = (J • ⊤ : Submodule R M).mkQ ∘ₗ e) (x : range e) :
    (quotSMulTopEquiv he h (Submodule.Quotient.mk x) : M ⧸ (J • ⊤ : Submodule R M)) =
      Submodule.Quotient.mk (x : M) := by
  rw [quotSMulTopEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    coe_quotEquivOfComp_mk, Submodule.mkQ_apply]

end LinearMap.IsIdempotentElem

section Nilpotent

open LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `e` and `f` are idempotent endomorphisms with `f e f - f` and `e f e - e` nilpotent, then
`e` maps the range of `f` bijectively onto the range of `e`. -/
theorem LinearMap.IsIdempotentElem.bijOn_range_of_isNilpotent {e f : Module.End R M}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hfef : IsNilpotent (f * e * f - f)) (hefe : IsNilpotent (e * f * e - e)) :
    Set.BijOn e (range f) (range e) := by
  refine ⟨fun x _ ↦ mem_range_self e x, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · -- The unit `1 + (f e f - f)` kills `x - y`, which `f` fixes and `e` kills.
    have hz : f (x - y) = x - y := hf.mem_range_iff.1 (sub_mem hx hy)
    have hez : e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : (1 + (f * e * f - f)) (x - y) = 0 := by
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.sub_apply, mul_apply_eq_comp,
        hz, hez, map_zero, add_sub_cancel]
    rw [← sub_eq_zero]
    exact ((Module.End.isUnit_iff _).1 hfef.isUnit_one_add).injective (h0.trans (map_zero _).symm)
  · -- The unit `u = 1 + (e f e - e)` commutes with `e` and satisfies `u e = e f e`.
    set u := 1 + (e * f * e - e)
    have hu := (Module.End.isUnit_iff u).1 hefe.isUnit_one_add
    have hue : u * e = e * f * e := by
      simp only [u, add_mul, one_mul, sub_mul, mul_assoc, he.eq, add_sub_cancel]
    have heu : e * u = e * f * e := by
      simp only [u, mul_add, mul_one, mul_sub, ← mul_assoc, he.eq, add_sub_cancel]
    obtain ⟨z, rfl⟩ := hu.2 y
    -- `e z = z`, since `u (e z) = e (u z) = u z`.
    have hez : e z = z := hu.1 <| by
      rw [← mul_apply_eq_comp, hue, ← heu, mul_apply_eq_comp, he.mem_range_iff.1 hy]
    refine ⟨f (e z), mem_range_self f _, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← hue, mul_apply_eq_comp, hez]

end Nilpotent

/-! ### Conjugacy of idempotents of equal rank -/

namespace Module.End

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two idempotent endomorphisms of a finite-dimensional vector space with ranges of the same
dimension are conjugate. -/
theorem exists_linearEquiv_semiconjBy_of_isIdempotentElem {p q : End K V} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : finrank K (LinearMap.range q) = finrank K (LinearMap.range p)) :
    ∃ e : V ≃ₗ[K] V, SemiconjBy (e : End K V) q p := by
  have hcp := LinearMap.IsIdempotentElem.isCompl hp
  have hcq := LinearMap.IsIdempotentElem.isCompl hq
  have hk : finrank K (LinearMap.ker q) = finrank K (LinearMap.ker p) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcp
    have h2 := Submodule.finrank_add_eq_of_isCompl hcq
    omega
  -- Bases adapted to `V = range q ⊕ ker q` and `V = range p ⊕ ker p`, with the same index type.
  let bq := ((finBasisOfFinrankEq K _ rfl).prod (finBasisOfFinrankEq K _ rfl)).map
    (Submodule.prodEquivOfIsCompl _ _ hcq)
  let bp := ((finBasisOfFinrankEq K _ h.symm).prod (finBasisOfFinrankEq K _ hk.symm)).map
    (Submodule.prodEquivOfIsCompl _ _ hcp)
  let e := bq.equiv bp (Equiv.refl _)
  have he (i) : e (bq i) = bp i := by simp [e]
  refine ⟨e, bq.ext fun i ↦ ?_⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, he]
  rcases i with i | i
  · rw [(LinearMap.IsIdempotentElem.mem_range_iff hq).1 (by simp [bq]), he,
      (LinearMap.IsIdempotentElem.mem_range_iff hp).1 (by simp [bp])]
  · -- The second block of each basis spans the kernel.
    have hbq : bq (.inr i) ∈ LinearMap.ker q := by simp [bq]
    have hbp : bp (.inr i) ∈ LinearMap.ker p := by simp [bp]
    rw [LinearMap.mem_ker.1 hbq, map_zero, LinearMap.mem_ker.1 hbp]

end Module.End

namespace Module.End

/-- The generalized `0`-eigenspace of an idempotent endomorphism is its kernel: since
`f ^ 2 = f`, the kernels of the powers of `f` stop growing at the first step. -/
@[simp]
theorem maxGenEigenspace_zero_eq_ker_of_isIdempotentElem {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (f : End R M) (hf : IsIdempotentElem f) :
    f.maxGenEigenspace 0 = LinearMap.ker f :=
  f.maxGenEigenspace_zero_eq_ker_of_ker_sq_eq (by rw [sq, hf.eq])

end Module.End

/-! ### Idempotents in a one-dimensional ring -/

namespace TauCeti

section FinrankOne

variable {K E : Type*} [DivisionRing K] [Ring E] [Module K E] [IsScalarTower K E E]

/-- **A one-dimensional ring has no nontrivial idempotents.** Let `E` be a
ring, also a module over a division ring `K` whose action on `E` is a scalar
tower over the multiplication of `E`, and suppose `E` has dimension one over
`K`. Then every idempotent element of `E` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_finrank_eq_one_of_isIdempotentElem
    (h : Module.finrank K E = 1) (e : E) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (n := 0) h
  have h1 : (1 : E) ≠ 0 := one_ne_zero
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).mp h e
  have hcc : IsIdempotentElem c := by
    refine smul_left_injective K h1 ?_
    simpa only [MonoidHom.smulOneHom_apply] using
      (map_mul (MonoidHom.smulOneHom : K →* E) c c).trans he.eq
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

end FinrankOne

end TauCeti
