/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Ordered
import TauCeti.LinearAlgebra.TensorProduct.Balanced.IsTensorProduct

/-!
# Induced modules and complements of the subalgebra

Let `A` and `H` be Lie subalgebras of a Lie algebra `L` over a commutative ring `R`, free over `R`
and complementary as submodules of `L`. For a left `U(H)`-module `W`, the induced module
`U(L) ⊗_{U(H)} W` restricts to `U(A)` as `U(A) ⊗ W`: by the Poincaré--Birkhoff--Witt theorem,
multiplication is a bijection `U(A) ⊗ U(H) → U(L)`, so the map `a ⊗ w ↦ a ⊗ w` is an equivalence
`U(A) ⊗ W ≃ U(L) ⊗_{U(H)} W` of left `U(A)`-modules. In particular the induced module is free over
`U(A)` whenever `W` is free over `R`, and a basis of `W` gives a basis of it.

If the complement `A` is only a submodule, then the induced module still consists of the sums of
elements `x ⊗ w`, with `x` an ordered monomial in generators of `A`. This is stated for the
extension of scalars along `U(H) → U(L)` for any homomorphism `H → L`, and for any family which
spans `L` together with its range. It needs no freeness.

For a semisimple Lie algebra, `H` a Borel subalgebra and `A` the opposite nilradical `n⁻`, this is
the freeness over `U(n⁻)` of the modules induced from the Borel subalgebra. For the module `W = R`
of a character of `H`, with the induced module presented as a quotient of `U(L)`, it is
`LieAlgebra.LieCharacter.cyclicEquivOfIsCompl`.

## Main definitions

* The action of `U(A)`, for a Lie subalgebra `A` of `L`, on an extension of scalars to `U(L)`.
* `LieSubalgebra.tensorEquivBalancedExtension`: the `U(A)`-linear equivalence
  `U(A) ⊗ W ≃ U(L) ⊗_{U(H)} W`.
* `LieSubalgebra.basisBalancedExtension`: the basis `1 ⊗ w i` of `U(L) ⊗_{U(H)} W` over `U(A)`
  given by a basis `w` of `W` over `R`.

## Main results

* `LieSubalgebra.free_balancedExtension_of_isCompl`: if `W` is free over `R`, then
  `U(L) ⊗_{U(H)} W` is free over `U(A)`.
* `LieSubalgebra.balancedExtension_one_tmul_injective`: `W` embeds in `U(L) ⊗_{U(H)} W` as
  `w ↦ 1 ⊗ w`.
* `TauCeti.BalancedExtension.exists_sum_tmul_pbwMonomial_eq`: generation by the ordered monomials in
  a family which spans `L` together with the range of `H → L`.

## References

* J. Dixmier, *Enveloping Algebras*, §5.1.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §1.3.
-/

public section

open TauCeti TensorProduct

attribute [local instance low] BalancedExtension.moduleBase

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Restriction

variable {B P : Type*} [Ring B] [AddCommGroup P] [Module B P]
  {f : B →+* _root_.UniversalEnvelopingAlgebra R L}

/-- For a Lie subalgebra `A` of `L`, the action of `U(A)` on an extension of scalars to `U(L)`,
restricted from the action of `U(L)`. -/
noncomputable instance (A : LieSubalgebra R L) :
    Module (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension f P) :=
  Module.compHom (BalancedExtension f P) (UniversalEnvelopingAlgebra.map R A.incl).toRingHom

/-- The restricted action of `U(A)` is the action of the image in `U(L)`. -/
theorem smul_balancedExtension (A : LieSubalgebra R L)
    (a : _root_.UniversalEnvelopingAlgebra R A) (x : BalancedExtension f P) :
    a • x = UniversalEnvelopingAlgebra.map R A.incl a • x :=
  (rfl)

/-- `U(A)` acts on `s ⊗ p` by left multiplication of its image in `U(L)` on `s`. -/
@[simp]
theorem smul_balancedExtension_tmul (A : LieSubalgebra R L)
    (a : _root_.UniversalEnvelopingAlgebra R A) (s : _root_.UniversalEnvelopingAlgebra R L)
    (p : P) :
    a • BalancedExtension.tmul f s p =
      BalancedExtension.tmul f (UniversalEnvelopingAlgebra.map R A.incl a * s) p := by
  rw [smul_balancedExtension, BalancedExtension.smul_tmul]

/-- The restricted action of `U(A)` is compatible with the `R`-action, so `U(A)`-linear maps
restrict scalars to `R`. -/
instance (A : LieSubalgebra R L) :
    IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension f P) :=
  (UniversalEnvelopingAlgebra.map R A.incl).isScalarTower_compHom (M := BalancedExtension f P)

end Restriction

variable (A H : LieSubalgebra R L)

local notation "UA" => _root_.UniversalEnvelopingAlgebra R A
local notation "UH" => _root_.UniversalEnvelopingAlgebra R H
local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)

variable {W : Type*} [AddCommGroup W] [Module R W]
  [Module (_root_.UniversalEnvelopingAlgebra R H) W]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) W]
  (h : IsCompl (A : Submodule R L) (H : Submodule R L)) [Module.Free R A] [Module.Free R H]

variable (W) in
/-- **The restriction of an induced module to a complementary subalgebra.** Let `A` and `H` be Lie
subalgebras of `L`, free over `R` and complementary as submodules. For every left `U(H)`-module
`W`, the map `U(A) ⊗ W → U(L) ⊗_{U(H)} W`, `a ⊗ w ↦ a ⊗ w`, is an equivalence of left
`U(A)`-modules. -/
noncomputable def tensorEquivBalancedExtension : UA ⊗[R] W ≃ₗ[UA] BalancedExtension Φ W :=
  ((isTensorProduct_mul A H h).tensorEquivBalancedExtension W).toAddEquiv.toLinearEquiv fun a t ↦
    (isTensorProduct_mul A H h).tensorEquivBalancedExtension_smul
      (map_mul (UniversalEnvelopingAlgebra.map R A.incl) a) t

@[simp]
theorem tensorEquivBalancedExtension_tmul (a : UA) (w : W) :
    tensorEquivBalancedExtension A H W h (a ⊗ₜ w) =
      BalancedExtension.tmul Φ (UniversalEnvelopingAlgebra.map R A.incl a) w := by
  simp [tensorEquivBalancedExtension]

@[simp]
theorem tensorEquivBalancedExtension_symm_tmul (a : UA) (w : W) :
    (tensorEquivBalancedExtension A H W h).symm
      (BalancedExtension.tmul Φ (UniversalEnvelopingAlgebra.map R A.incl a) w) = a ⊗ₜ w := by
  rw [LinearEquiv.symm_apply_eq, tensorEquivBalancedExtension_tmul]

/-- The inverse equivalence sends `1 ⊗ w` to `1 ⊗ w`. -/
@[simp]
theorem tensorEquivBalancedExtension_symm_one_tmul (w : W) :
    (tensorEquivBalancedExtension A H W h).symm (BalancedExtension.tmul Φ 1 w) = 1 ⊗ₜ w := by
  simpa using tensorEquivBalancedExtension_symm_tmul A H h 1 w

/-- The inverse equivalence sends `(a * b) ⊗ w`, for `a ∈ U(A)` and `b ∈ U(H)`, to `a ⊗ b • w`. -/
@[simp]
theorem tensorEquivBalancedExtension_symm_mul_tmul (a : UA) (b : UH) (w : W) :
    (tensorEquivBalancedExtension A H W h).symm (BalancedExtension.tmul Φ
      (UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R H.incl b) w) =
      a ⊗ₜ (b • w) := by
  simpa [tensorEquivBalancedExtension] using
    (isTensorProduct_mul A H h).tensorEquivBalancedExtension_symm_mul_tmul a b w

/-- `tensorEquivBalancedExtension` is natural in the `U(H)`-module `W`. -/
theorem map_tensorEquivBalancedExtension {W' : Type*} [AddCommGroup W'] [Module R W']
    [Module UH W'] [IsScalarTower R UH W'] (φ : W →ₗ[UH] W') (t : UA ⊗[R] W) :
    BalancedExtension.map Φ φ (tensorEquivBalancedExtension A H W h t) =
      tensorEquivBalancedExtension A H W' h (LinearMap.lTensor UA (φ.restrictScalars R) t) := by
  simpa [tensorEquivBalancedExtension] using
    (isTensorProduct_mul A H h).map_tensorEquivBalancedExtension φ t

/-- A basis `w` of `W` over `R` gives the basis `1 ⊗ w i` of the induced module
`U(L) ⊗_{U(H)} W` over `U(A)`. -/
noncomputable def basisBalancedExtension {ι : Type*} (b : Module.Basis ι R W) :
    Module.Basis ι UA (BalancedExtension Φ W) :=
  (Algebra.TensorProduct.basis UA b).map (tensorEquivBalancedExtension A H W h)

@[simp]
theorem basisBalancedExtension_apply {ι : Type*} (b : Module.Basis ι R W) (i : ι) :
    basisBalancedExtension A H h b i = BalancedExtension.tmul Φ 1 (b i) := by
  simp [basisBalancedExtension]

/-- The coordinates of `a ⊗ w` in `basisBalancedExtension` are `a` times those of `w` in `b`. -/
@[simp]
theorem basisBalancedExtension_repr_tmul {ι : Type*} (b : Module.Basis ι R W) (a : UA) (w : W) :
    (basisBalancedExtension A H h b).repr
        (BalancedExtension.tmul Φ (UniversalEnvelopingAlgebra.map R A.incl a) w) =
      a • Finsupp.mapRange (algebraMap R UA) (map_zero _) (b.repr w) := by
  simp [basisBalancedExtension]

/-- The coordinates of `1 ⊗ w` in `basisBalancedExtension` are those of `w` in `b`. -/
@[simp]
theorem basisBalancedExtension_repr_one_tmul {ι : Type*} (b : Module.Basis ι R W) (w : W) :
    (basisBalancedExtension A H h b).repr (BalancedExtension.tmul Φ 1 w) =
      Finsupp.mapRange (algebraMap R UA) (map_zero _) (b.repr w) := by
  simpa using basisBalancedExtension_repr_tmul A H h b 1 w

include h in
/-- If `W` is free over `R`, the induced module `U(L) ⊗_{U(H)} W` is free over `U(A)`. -/
theorem free_balancedExtension_of_isCompl [Module.Free R W] :
    Module.Free UA (BalancedExtension Φ W) :=
  .of_equiv (tensorEquivBalancedExtension A H W h)

omit [Module R W] [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) W] in
include h in
/-- **`W` embeds in the induced module**: the map `W → U(L) ⊗_{U(H)} W`, `w ↦ 1 ⊗ w`, is
injective. -/
theorem balancedExtension_one_tmul_injective :
    Function.Injective (BalancedExtension.tmul Φ 1 : W → BalancedExtension Φ W) := by
  -- `W` is an `R`-module through `R → U(H)`.
  let : Module R W := Module.compHom W (algebraMap R UH)
  have : IsScalarTower R UH W := .of_algebraMap_smul fun _ _ ↦ rfl
  -- A left inverse is `U(L) ⊗_{U(H)} W ≃ U(A) ⊗ W → W`, `a ⊗ w ↦ ε(a) w`, where `ε` is the
  -- counit of `U(A)`.
  let ε : UA →ₗ[R] R := (Bialgebra.counitAlgHom R UA).toLinearMap
  refine Function.LeftInverse.injective (g := fun d ↦ TensorProduct.lid R W
    (ε.rTensor W ((tensorEquivBalancedExtension A H W h).symm d))) fun w ↦ ?_
  simp [ε]

end LieSubalgebra

namespace TauCeti.BalancedExtension

open Module TauCeti.UniversalEnvelopingAlgebra

variable {R H L W : Type*} [CommRing R] [LieRing H] [LieAlgebra R H] [LieRing L] [LieAlgebra R L]
  [AddCommGroup W] [Module (_root_.UniversalEnvelopingAlgebra R H) W]

/-- **Ordered monomials generate an induced module.** Let `f : H → L` be a homomorphism of Lie
algebras and let `b` be a family which, together with the range of `f`, spans `L`. Then every
element of `U(L) ⊗_{U(H)} W` is a sum of elements `x ⊗ w`, with `x` an ordered monomial in the
family `b`. -/
theorem exists_sum_tmul_pbwMonomial_eq (f : H →ₗ⁅R⁆ L) {ι : Type*} [LinearOrder ι] {b : ι → L}
    (hb : Submodule.span R (Set.range b) ⊔ LinearMap.range (f : H →ₗ[R] L) = ⊤)
    (t : BalancedExtension (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R f)) W) :
    ∃ w : (ι →₀ ℕ) →₀ W, (w.sum fun α w ↦
      tmul _ (pbwMonomial R L b (α.toMultiset.sort (· ≤ ·))) w) = t := by
  -- The sums of the asserted form are a submonoid.
  let S : AddSubmonoid (BalancedExtension
      (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R f)) W) :=
    AddMonoidHom.mrange (Finsupp.liftAddHom (M := W) fun α : ι →₀ ℕ ↦
      AddMonoidHom.mk' (tmul (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R f))
        (pbwMonomial R L b (α.toMultiset.sort (· ≤ ·)))) fun _ _ ↦ tmul_add _ _ _)
  suffices t ∈ S by simpa [S] using this
  -- Order the family `b` before all the elements of the range of `f`.
  let _ : LinearOrder H := IsWellOrder.linearOrder WellOrderingRel
  let e : ι ⊕ₗ H → L := fun x ↦ Sum.elim b f (ofLex x)
  have he : Submodule.span R (Set.range e) = ⊤ := by
    have : Set.range e = Set.range b ∪ Set.range f :=
      (ofLex.surjective.range_comp (Sum.elim b f)).trans (Set.Sum.elim_range b f)
    rw [this, Submodule.span_union, ← hb, ← LieHom.coe_toLinearMap, ← LinearMap.coe_range,
      Submodule.span_eq]
  induction t using induction_on with
  | add x y hx hy => exact add_mem hx hy
  | tmul s w =>
    have hs := span_iUnion_orderedPBWMonomials_eq_top R L e he ▸ Submodule.mem_top (x := s)
    induction hs using Submodule.span_induction generalizing w with
    | zero => simp
    | add x y _ _ hx hy => rw [add_tmul]; exact add_mem (hx w) (hy w)
    | smul r x _ hx =>
      have := hx (algebraMap R (_root_.UniversalEnvelopingAlgebra R H) r • w)
      rwa [tmul_smul, RingHom.coe_coe, AlgHom.commutes, ← Algebra.commutes,
        ← Algebra.smul_def] at this
    | mem x hx =>
      obtain ⟨_, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨word, hword, -, rfl⟩ := (mem_orderedPBWMonomials_iff R L e).1 hx
      obtain ⟨⟨α, β⟩, hαβ⟩ := Finsupp.sumLexFinsuppEquivProdFinsupp.symm.surjective
        (Multiset.toFinsupp (word : Multiset (ι ⊕ₗ H)))
      have hsort : word = (Finsupp.sumLexFinsuppEquivProdFinsupp.symm (α, β)).toMultiset.sort
          (· ≤ ·) := by
        rw [hαβ, Multiset.toFinsupp_toMultiset, Multiset.coe_sort, List.mergeSort_eq_self _ hword]
      refine ⟨Finsupp.single α (pbwMonomial R H id (β.toMultiset.sort (· ≤ ·)) • w), ?_⟩
      rw [hsort, pbwMonomial_sort_toMultiset_sumLex]
      simp [e, tmul_smul, map_pbwMonomial]

end TauCeti.BalancedExtension
