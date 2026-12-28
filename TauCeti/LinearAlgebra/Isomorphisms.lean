/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Colon

/-!
# Inverses up to a scalar

If an element `c` of a commutative ring kills the kernel of a linear map `f : M → N` and `b`
kills its cokernel, then `f` has an inverse up to `b * c`: the linear map
`LinearMap.scaledInverse f : N → M` with `f ∘ g = (b * c) •` and `g ∘ f = (b * c) •`. It sends `n`
to `c • m` for every `m` with `f m = b • n` (`LinearMap.scaledInverse_eq`): such an `m` exists
because `b` kills the cokernel, and two choices differ by an element of the kernel, which `c`
kills. The map is built from the first isomorphism theorem `LinearMap.quotKerEquivRange`. It is a
selected element of the fibre of `f` over `(b * c) • n`, not the only one: over `ℤ`, the
reduction `ℤ ⧸ 25 → ℤ ⧸ 5` with `b = c = 5` has scaled inverse zero, while the fibre over zero
has five elements.

If `f = s ∘ r` and `c` also kills the kernel of `s`, the scaled inverse is computed through any
preimage under `s`: `s z = n` implies `r (g n) = (b * c) • z`
(`LinearMap.apply_scaledInverse_of_comp_eq`). This is the form in which classes are descended
along a restriction map of cohomology with bounded kernel and cokernel (Castella–Hsieh, §7.2) and
then compared with a class in an intermediate cohomology group, with no injectivity assumed of the
restriction from that intermediate group.

Such bounds compose: if `a` kills the kernel (or the cokernel) of `f : M → N` and `b` kills that of
`g : N → P`, then `a * b` kills the kernel (or the cokernel) of `g ∘ f`
(`LinearMap.mul_mem_annihilator_ker_comp`, `LinearMap.mul_mem_annihilator_range_comp`).

A linear map with a linear map `g` such that both composites are multiplication by the same unit
is bijective (`LinearMap.bijective_of_comp_eq_smul`). If only `g ∘ f` is multiplication by a
scalar, and that scalar is regular on the source of `f`, then `f` is injective
(`LinearMap.injective_of_comp_eq_smul`).

The endomorphism of the range of `ι` induced through `LinearMap.quotKerEquivRange` by an
endomorphism `f` preserving `ker ι` sends `ι x` to `ι (f x)`
(`LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict`).

The file also records the values of Mathlib's third isomorphism theorems
`Submodule.quotientQuotientEquivQuotient` and `Submodule.quotientQuotientEquivQuotientSup` on
representatives (`Submodule.quotientQuotientEquivQuotient_mk`,
`Submodule.quotientQuotientEquivQuotientSup_mk_mk`).

## References

* F. Castella and M.-L. Hsieh, *Heegner cycles and `p`-adic `L`-functions*, §7.2.
-/

public section

namespace LinearMap

variable {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

section ScaledInverse

variable (f : M →ₗ[A] N) {b c : A} (hker : c ∈ Module.annihilator A (ker f))
  (hcoker : b ∈ Module.annihilator A (N ⧸ range f))

/-- **The inverse of `f` up to `b * c`.** If `c` kills the kernel and `b` kills the cokernel of
`f : M → N`, this is the linear map `N → M` sending `n` to `c • m` for any `m` with
`f m = b • n` (`LinearMap.scaledInverse_eq`). Such an `m` exists because `b` kills the cokernel,
and `c • m` does not depend on its choice because `c` kills the kernel. It satisfies
`f ∘ g = (b * c) •` and `g ∘ f = (b * c) •`. -/
noncomputable def scaledInverse : N →ₗ[A] M :=
  (ker f).liftQ (c • LinearMap.id)
      (fun m hm ↦ mem_ker.mpr (Submodule.mem_annihilator.mp hker m hm)) ∘ₗ
    (f.quotKerEquivRange.symm : range f →ₗ[A] M ⧸ ker f) ∘ₗ
    (b • LinearMap.id).codRestrict _ (Submodule.mem_annihilator_quotient_iff.mp hcoker)

/-- **Characterization of `LinearMap.scaledInverse`.** It sends `n` to `c • m` for every `m` with
`f m = b • n`. -/
theorem scaledInverse_eq {m : M} {n : N} (h : f m = b • n) :
    f.scaledInverse hker hcoker n = c • m := by
  rw [scaledInverse, comp_apply, comp_apply,
    show (b • LinearMap.id).codRestrict (range f) _ n = ⟨f m, mem_range_self f m⟩ from
      Subtype.ext (by simp [h])]
  simp

/-- `f (g n) = (b * c) • n` for the inverse `g` of `f` up to `b * c`. -/
@[simp]
theorem apply_scaledInverse_apply (n : N) :
    f (f.scaledInverse hker hcoker n) = (b * c) • n := by
  obtain ⟨m, hm⟩ := Submodule.mem_annihilator_quotient_iff.mp hcoker n
  rw [scaledInverse_eq f hker _ hm, map_smul, hm, smul_smul, mul_comm]

/-- `g (f m) = (b * c) • m` for the inverse `g` of `f` up to `b * c`. -/
@[simp]
theorem scaledInverse_apply_apply (m : M) :
    f.scaledInverse hker hcoker (f m) = (b * c) • m := by
  rw [scaledInverse_eq f hker hcoker (map_smul f b m), smul_smul, mul_comm]

/-- The inverse `g` of `f` up to `b * c` satisfies `f ∘ g = (b * c) •`. -/
theorem comp_scaledInverse : f ∘ₗ f.scaledInverse hker hcoker = lsmul A N (b * c) :=
  ext fun n ↦ by simp

/-- The inverse `g` of `f` up to `b * c` satisfies `g ∘ f = (b * c) •`. -/
theorem scaledInverse_comp : f.scaledInverse hker hcoker ∘ₗ f = lsmul A M (b * c) :=
  ext fun m ↦ by simp

/-- **The inverse up to a scalar through a factorization.** Let `f = s ∘ r` and suppose that `c`
kills the kernel of `s` as well. If `s z = n`, then `r` sends the image of `n` under the inverse of
`f` up to `b * c` to `(b * c) • z`. No injectivity of `s` is needed. -/
theorem apply_scaledInverse_of_comp_eq {r : M →ₗ[A] P} {s : P →ₗ[A] N} (hrs : s ∘ₗ r = f)
    (hs : c ∈ Module.annihilator A (ker s)) {n : N} {z : P} (hz : s z = n) :
    r (f.scaledInverse hker hcoker n) = (b * c) • z := by
  obtain ⟨m, hm⟩ := Submodule.mem_annihilator_quotient_iff.mp hcoker n
  -- `s (r m) = b • n = s (b • z)`, so `r m - b • z` lies in the kernel of `s`, which `c` kills.
  have hsr : s (r m) = f m := LinearMap.congr_fun hrs m
  have hmem : r m - b • z ∈ ker s := by simp [hsr, hm, hz]
  have hc : c • (r m - b • z) = 0 := Submodule.mem_annihilator.mp hs _ hmem
  rw [smul_sub, sub_eq_zero] at hc
  rw [scaledInverse_eq f hker _ hm, map_smul, hc, smul_smul, mul_comm]

end ScaledInverse

/-- A linear map `f : M → N` with a linear map `g` such that `g ∘ f = s •` for a scalar `s` that is
regular on `M` is injective. Over `ℤ` this applies to every `s ≠ 0` when `M` is torsion-free. -/
theorem injective_of_comp_eq_smul {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} {g : N →ₗ[R] M} {s : R}
    (hs : IsSMulRegular M s) (hgf : g ∘ₗ f = s • LinearMap.id) : Function.Injective f := by
  refine Function.Injective.of_comp (f := g) ?_
  rw [← LinearMap.coe_comp, hgf]
  exact hs

/-- A linear map `f` with a linear map `g` such that `g ∘ f = s •` and `f ∘ g = s •` for a unit
`s` is bijective: `s⁻¹ • g` is its inverse. -/
theorem bijective_of_comp_eq_smul {f : M →ₗ[A] N} {g : N →ₗ[A] M} {s : A} (hs : IsUnit s)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id) :
    Function.Bijective f :=
  (LinearEquiv.ofLinearMap f (((hs.unit⁻¹ : Aˣ) : A) • g)
    (by rw [comp_smul, hfg, smul_smul, hs.val_inv_mul, one_smul])
    (by rw [smul_comp, hgf, smul_smul, hs.val_inv_mul, one_smul]) : M ≃ₗ[A] N).bijective

/-- If `a` kills the kernel of `f` and `b` kills the kernel of `g`, then `a * b` kills the kernel
of `g ∘ f`. -/
theorem mul_mem_annihilator_ker_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) {a b : A}
    (ha : a ∈ Module.annihilator A (ker f)) (hb : b ∈ Module.annihilator A (ker g)) :
    a * b ∈ Module.annihilator A (ker (g ∘ₗ f)) := by
  refine Submodule.mem_annihilator.mpr fun m hm ↦ ?_
  have hbm : b • m ∈ ker f := by simpa using Submodule.mem_annihilator.mp hb (f m) hm
  rw [mul_smul, Submodule.mem_annihilator.mp ha _ hbm]

/-- If `a` kills the cokernel of `f` and `b` kills the cokernel of `g`, then `a * b` kills the
cokernel of `g ∘ f`. -/
theorem mul_mem_annihilator_range_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) {a b : A}
    (ha : a ∈ Module.annihilator A (N ⧸ range f)) (hb : b ∈ Module.annihilator A (P ⧸ range g)) :
    a * b ∈ Module.annihilator A (P ⧸ range (g ∘ₗ f)) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at ha hb ⊢
  intro y _
  obtain ⟨n, hn⟩ := hb y trivial
  obtain ⟨m, hm⟩ := ha n trivial
  exact ⟨m, by rw [comp_apply, hm, map_smul, hn, mul_smul]⟩

/-- The endomorphism of the range of `ι` induced by an endomorphism `f` that preserves `ker ι`
sends `ι x` to `ι (f x)`. -/
@[simp]
theorem quotKerEquivRange_conj_mapQ_rangeRestrict (ι : M →ₗ[A] N) (f : Module.End A M)
    (hf : ι.ker ≤ ι.ker.comap f) (x : M) :
    ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker f hf) (ι.rangeRestrict x) =
      ι.rangeRestrict (f x) := by
  simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image, Subtype.ext_iff,
    LinearMap.quotKerEquivRange_apply_mk]

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The third isomorphism theorem `(M ⧸ S) ⧸ (T ⧸ S) ≃ M ⧸ T` sends the class of `x : M ⧸ S` to
its image under the quotient map `M ⧸ S → M ⧸ T`. -/
@[simp]
theorem quotientQuotientEquivQuotient_mk (S T : Submodule R M) (h : S ≤ T) (x : M ⧸ S) :
    quotientQuotientEquivQuotient S T h (Quotient.mk x) = mapQ S T LinearMap.id h x :=
  quotientQuotientEquivQuotientAux_mk S T h x

/-- The third isomorphism theorem `(M ⧸ S) ⧸ (T ⧸ S) ≃ M ⧸ (S ⊔ T)` sends the class of the class
of `x` to the class of `x`. -/
@[simp]
theorem quotientQuotientEquivQuotientSup_mk_mk (S T : Submodule R M) (x : M) :
    quotientQuotientEquivQuotientSup S T (Quotient.mk (Quotient.mk x)) = Quotient.mk x := by
  rw [quotientQuotientEquivQuotientSup, LinearEquiv.trans_apply, quotEquivOfEq_mk]
  exact quotientQuotientEquivQuotientAux_mk_mk _ _ _ _

end Submodule
