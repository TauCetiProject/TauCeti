/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.Straightening
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.MixedBasis.Coalgebra
public import TauCeti.Algebra.Lie.Chevalley.SignComparison
public import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.BigOperators.Group.List

/-!
# The full-lattice Kostant form as an integral Hopf algebra

Let `P` be a finite integral root pairing with a table `c` of Chevalley constants, let `bY` be a
basis of the whole cocharacter lattice `Y`, and let `s` enumerate the roots and the basis vectors.
The Kostant form `kostantForm E H` of the root vectors `E` and the Cartan vectors `H` of `bY` is a
Hopf algebra over `ℤ` (`TauCeti.UniversalEnvelopingAlgebra.instHopfAlgebraKostantForm`), and
`kostantFormBasis c bY s` is an integral basis of it. This file computes the Hopf operations in
this basis and transports the form along the changes of choices.

* The coproduct of a basis vector splits each exponent with coefficient one, and its counit is one
  exactly at the zero exponent. The mixed PBW lattice of the enumerated basis, with its coalgebra
  `Module.Basis.pbwKostantLatticeCoalgebra`, is the Kostant form as a coalgebra.
* The antipode reverses the order of the factors, multiplies the root divided powers of degree `n`
  by `(-1) ^ n` and replaces the binomial coefficients of `H` by those of `-H`.
* Multiplication respects the total degree: the product of basis vectors of degrees `m` and `n` is
  an integral combination of basis vectors of degree at most `m + n`.
* An integral Lie isomorphism between the Chevalley Lie algebras of two tables that fixes `Y` and
  multiplies the root vectors by signs restricts to a Hopf isomorphism that sends each basis vector
  to a signed basis vector. With prescribed signs on
  the simple roots of a base, such an isomorphism exists for any two tables, and it can be composed
  with a rational realization of the Lie algebra, such as the Geck realization of
  `RootPairing.ChevalleyLieAlgebra.frameHom`.

The other changes of choices need no new statement. Two enumerations `s` give two bases of the
same Kostant form. Two bases of `Y` give Cartan families with the same integral span, hence the
same Kostant form by `TauCeti.UniversalEnvelopingAlgebra.kostantForm_eq_of_cartan_span_eq`, and
`TauCeti.UniversalEnvelopingAlgebra.kostantFormEquivOfEq` identifies their Hopf structures.

## Main results

* `RootPairing.ChevalleyLieAlgebra.comul_kostantFormBasis`,
  `RootPairing.ChevalleyLieAlgebra.counit_kostantFormBasis` and
  `RootPairing.ChevalleyLieAlgebra.antipode_kostantFormBasis`: the Hopf operations on the basis.
* `RootPairing.ChevalleyLieAlgebra.pbwKostantLatticeCoalgEquiv`: the coalgebra comparison with the
  mixed PBW lattice.
* `RootPairing.ChevalleyLieAlgebra.kostantFormBasis_repr_mul_eq_zero`: the degree filtration.
* `RootPairing.ChevalleyLieAlgebra.kostantFormSignEquiv` and
  `RootPairing.ChevalleyLieAlgebra.exists_kostantFormSignEquiv`: transport between tables.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.12.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y J : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y}

/-! ### The Hopf operations on the integral basis -/

section Hopf

variable (c : P.ChevalleyConstants) (bY : Basis J ℤ Y) {r : ℕ} (s : Fin r ≃ ι ⊕ J)

-- The root vectors and the Cartan vectors of `bY` of a table, in the rational Lie algebra.
local notation "E[" c "]" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H[" c "]" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)

/-- The integral basis of the Kostant form is the mixed PBW basis of the enumerated Chevalley basis,
read through the equality of the two lattices. -/
private theorem coe_kostantFormBasis_eq (a : Fin r → ℕ) :
    (kostantFormBasis c bY s a : U) =
      ((enumeratedBasis c bY s).pbwKostantLatticeBasis {k | (s k).isRight} a : U) := by
  rw [kostantFormBasis_apply, Basis.coe_pbwKostantLatticeBasis, pbwKostantBasis_enumeratedBasis,
    SubmonoidClass.coe_list_prod, List.map_ofFn, Function.comp_def]

/-- **The coproduct of the integral PBW basis.** Each exponent splits independently into two parts
with coefficient one, and both tensor legs keep the order of the enumeration. -/
theorem comul_kostantFormBasis (a : Fin r → ℕ) :
    Coalgebra.comul (R := ℤ) (kostantFormBasis c bY s a) =
      ∑ p ∈ Fintype.piFinset (fun k ↦ Finset.antidiagonal (a k)),
        kostantFormBasis c bY s (fun k ↦ (p k).1) ⊗ₜ[ℤ]
          kostantFormBasis c bY s (fun k ↦ (p k).2) := by
  simp only [kostantFormBasis_apply, kostantForm_comul, AlgHom.toLinearMap_apply]
  exact kostantFormComul_prod_ofFn_generator _ _ s a

/-- **The counit of the integral PBW basis** is one at the zero exponent and zero elsewhere. -/
theorem counit_kostantFormBasis (a : Fin r → ℕ) :
    Coalgebra.counit (R := ℤ) (kostantFormBasis c bY s a) = if a = 0 then 1 else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [kostantForm_counit, AlgHom.toLinearMap_apply, intCast_kostantFormCounit_apply,
    coe_kostantFormBasis_eq, ← Basis.intCast_counit_pbwKostantLattice,
    Basis.counit_pbwKostantLatticeBasis]

/-- The mixed PBW lattice of the enumerated Chevalley basis, with its coalgebra
`Module.Basis.pbwKostantLatticeCoalgebra`, is the Kostant form with the coalgebra of its Hopf
algebra structure: the identification of the two lattices is a coalgebra equivalence. -/
noncomputable def pbwKostantLatticeCoalgEquiv :
    (enumeratedBasis c bY s).pbwKostantLattice {k | (s k).isRight} ≃ₗc[ℤ]
      kostantForm E[c] H[c] where
  __ := ((enumeratedBasis c bY s).pbwKostantLatticeBasis _).equiv (kostantFormBasis c bY s)
    (Equiv.refl _)
  counit_comp := ((enumeratedBasis c bY s).pbwKostantLatticeBasis _).ext fun a ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      Basis.equiv_apply, Equiv.refl_apply, counit_kostantFormBasis,
      Basis.counit_pbwKostantLatticeBasis]
  map_comp_comul := ((enumeratedBasis c bY s).pbwKostantLatticeBasis _).ext fun a ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      Basis.equiv_apply, Equiv.refl_apply, Basis.comul_pbwKostantLatticeBasis,
      comul_kostantFormBasis, map_sum, TensorProduct.map_tmul]

/-- The coalgebra comparison sends the mixed PBW basis to the integral basis of the Kostant
form. -/
@[simp]
theorem pbwKostantLatticeCoalgEquiv_pbwKostantLatticeBasis (a : Fin r → ℕ) :
    pbwKostantLatticeCoalgEquiv c bY s
        ((enumeratedBasis c bY s).pbwKostantLatticeBasis {k | (s k).isRight} a) =
      kostantFormBasis c bY s a :=
  -- The coalgebra equivalence is built on `Basis.equiv`, whose computation rule applies.
  Basis.equiv_apply _ a _ _

/-- The coalgebra comparison is the identity on underlying elements of the enveloping algebra. -/
@[simp]
theorem coe_pbwKostantLatticeCoalgEquiv_apply
    (x : (enumeratedBasis c bY s).pbwKostantLattice {k | (s k).isRight}) :
    (pbwKostantLatticeCoalgEquiv c bY s x : U) = x := by
  have h : (kostantForm E[c] H[c]).subtype.toAddMonoidHom.toIntLinearMap ∘ₗ
      (pbwKostantLatticeCoalgEquiv c bY s).toLinearMap = Submodule.subtype _ :=
    ((enumeratedBasis c bY s).pbwKostantLatticeBasis _).ext fun a ↦ by
      simp only [RingHom.toAddMonoidHom_eq_coe, CoalgHom.toLinearMap_eq_ofClass,
        LinearMap.coe_comp, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass,
        Subring.coe_subtype, LinearMap.coe_ofClass, CoalgEquiv.coe_toCoalgHom, Function.comp_apply,
        pbwKostantLatticeCoalgEquiv_pbwKostantLatticeBasis, coe_kostantFormBasis_eq,
        Submodule.subtype_apply]
  exact LinearMap.congr_fun h x

/-- **The antipode of the integral PBW basis.** It reverses the order of the factors and applies
the antipode to each of them; see `TauCeti.UniversalEnvelopingAlgebra.antipode_kostantGenerator_inl`
and `TauCeti.UniversalEnvelopingAlgebra.coe_antipode_kostantGenerator_inr` for the factors. -/
theorem antipode_kostantFormBasis (a : Fin r → ℕ) :
    HopfAlgebra.antipode ℤ (kostantFormBasis c bY s a) =
      (List.ofFn fun k ↦
        HopfAlgebra.antipode ℤ (kostantGenerator E[c] H[c] (s k) (a k))).reverse.prod := by
  apply MulOpposite.op_injective
  rw [kostantFormBasis_apply, ← HopfAlgebra.antipodeAlgHomOp_apply, map_list_prod,
    MulOpposite.op_list_prod]
  simp [List.map_ofFn, Function.comp_def, List.map_reverse]

/-- A basis vector of the Kostant form lies in the integral span of the words in the generators
of total degree at most its total exponent. -/
private theorem coe_kostantFormBasis_mem_weightedWordSpan (a : Fin r → ℕ) :
    (kostantFormBasis c bY s a : U) ∈ weightedWordSpan ℤ
      (fun p : (ι ⊕ J) × ℕ ↦ (kostantGenerator E[c] H[c] p.1 p.2 : U)) Prod.snd (∑ k, a k) := by
  rw [kostantFormBasis_apply, SubmonoidClass.coe_list_prod, List.map_ofFn]
  simpa [List.map_ofFn, Function.comp_def, List.sum_ofFn] using
    prod_mem_weightedWordSpan ℤ (fun p : (ι ⊕ J) × ℕ ↦ (kostantGenerator E[c] H[c] p.1 p.2 : U))
      Prod.snd (List.ofFn fun k ↦ (s k, a k)) (d := ∑ k, a k) (by simp [List.sum_ofFn])

/-- **The integral PBW basis is filtered by total degree.** The product of two basis vectors of
total degrees `m` and `n` is an integral combination of basis vectors of total degree at most
`m + n`. -/
theorem kostantFormBasis_repr_mul_eq_zero {a b d : Fin r → ℕ}
    (hd : ∑ k, a k + ∑ k, b k < ∑ k, d k) :
    (kostantFormBasis c bY s).repr (kostantFormBasis c bY s a * kostantFormBasis c bY s b) d =
      0 := by
  have hmul := mul_mem_weightedWordSpan ℤ _ _ (coe_kostantFormBasis_mem_weightedWordSpan c bY s a)
    (coe_kostantFormBasis_mem_weightedWordSpan c bY s b)
  rw [weightedWordSpan_kostantGenerator_eq_orderedFactorSpan c bY s, orderedFactorSpan_def,
    ← Subring.coe_mul] at hmul
  -- The ordered products of bounded degree are the images of the basis vectors of bounded degree.
  let φ := (kostantForm E[c] H[c]).subtype.toAddMonoidHom.toIntLinearMap
  have hset : {x | ∃ a' : Fin r → ℕ, ∑ k, a' k ≤ ∑ k, a k + ∑ k, b k ∧
      (List.ofFn fun k ↦ (kostantGenerator E[c] H[c] (s k) (a' k) : U)).prod = x} =
      φ '' (kostantFormBasis c bY s '' {d' | ∑ k, d' k ≤ ∑ k, a k + ∑ k, b k}) := by
    ext x
    simp [φ, kostantFormBasis_apply, SubmonoidClass.coe_list_prod, List.map_ofFn,
      Function.comp_def]
  rw [hset, Submodule.span_image, Submodule.mem_map] at hmul
  obtain ⟨y, hy, hyx⟩ := hmul
  obtain rfl : y = _ := Subtype.ext hyx
  exact Finsupp.notMem_support_iff.1 fun h ↦ (((Basis.mem_span_image _).1 hy h).trans_lt hd).false

end Hopf

/-! ### Transport between tables of Chevalley constants -/

section Transport

variable {c c' : P.ChevalleyConstants} (bY : Basis J ℤ Y) {r : ℕ} (s : Fin r ≃ ι ⊕ J)
  (f : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c') (u : ι → ℤˣ)
  (hy : ∀ y, f (cartan c y) = cartan c' y) (hr : ∀ i, f (root c i) = (u i : ℤ) • root c' i)

-- The root vectors and the Cartan vectors of `bY` of a table, in the rational Lie algebra.
local notation "E[" c "]" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H[" c "]" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

include hy hr in
/-- The rational extension of `f` maps the generators of the Kostant form of `c` to signed
generators of the Kostant form of `c'`, so the two forms correspond. -/
private theorem kostantForm_baseChange_eq :
    kostantForm (fun i ↦ LieEquiv.baseChange ℚ f (E[c] i))
      (fun j ↦ LieEquiv.baseChange ℚ f (H[c] j)) = kostantForm E[c'] H[c'] := by
  have hE : (fun i ↦ LieEquiv.baseChange ℚ f (E[c] i)) = fun i ↦ (u i : ℤ) • E[c'] i := by
    ext i
    rw [LieEquiv.baseChange_tmul, hr, TensorProduct.tmul_smul]
  have hH : (fun j ↦ LieEquiv.baseChange ℚ f (H[c] j)) = H[c'] := by
    ext j
    rw [LieEquiv.baseChange_tmul, hy]
  rw [hE, hH, kostantForm_units_zsmul]

/-- **Transport of the Kostant form along a change of signs.** An integral Lie isomorphism between
the Chevalley Lie algebras of two tables of Chevalley constants that fixes `Y` and multiplies each
root vector by a sign restricts to an integral Hopf isomorphism of their Kostant forms. -/
noncomputable def kostantFormSignEquiv :
    kostantForm E[c] H[c] ≃ₐc[ℤ] kostantForm E[c'] H[c'] :=
  (kostantFormBialgEquiv (LieEquiv.baseChange ℚ f) E[c] H[c]).trans
    (kostantFormEquivOfEq _ _ (kostantForm_baseChange_eq bY f u hy hr))

/-- The transport acts by the enveloping-algebra map of the rational extension of `f`. -/
@[simp]
theorem coe_kostantFormSignEquiv_apply (x : kostantForm E[c] H[c]) :
    (kostantFormSignEquiv bY f u hy hr x :
        _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c')) =
      map ℚ (LieEquiv.baseChange ℚ f).toLieHom x := by
  simp [kostantFormSignEquiv]

/-- The transport multiplies a root divided power of degree `n` by the `n`-th power of the sign
of its root, and fixes the toral binomials. -/
theorem kostantFormSignEquiv_kostantGenerator (p : ι ⊕ J) (n : ℕ) :
    kostantFormSignEquiv bY f u hy hr (kostantGenerator E[c] H[c] p n) =
      ((Sum.elim u 1 p : ℤˣ) : ℤ) ^ n • kostantGenerator E[c'] H[c'] p n := by
  apply Subtype.ext
  rw [coe_kostantFormSignEquiv_apply, AddSubgroupClass.coe_zsmul]
  rcases p with i | j
  · rw [coe_kostantGenerator_inl, coe_kostantGenerator_inl, Associative.map_dividedPower,
      map_ι, LieEquiv.coe_toLieHom, LieEquiv.baseChange_tmul, hr, TensorProduct.tmul_smul,
      map_zsmul, Associative.dividedPower_zsmul, Sum.elim_inl]
  · rw [coe_kostantGenerator_inr, coe_kostantGenerator_inr, Ring.map_choose, map_ι,
      LieEquiv.coe_toLieHom, LieEquiv.baseChange_tmul, hy, Sum.elim_inr]
    simp

/-- **The transport of the integral PBW basis.** A basis vector is sent to the basis vector with
the same exponents, multiplied by the product of the signs of its root factors. -/
theorem kostantFormSignEquiv_kostantFormBasis (a : Fin r → ℕ) :
    kostantFormSignEquiv bY f u hy hr (kostantFormBasis c bY s a) =
      (∏ k, ((Sum.elim u 1 (s k) : ℤˣ) : ℤ) ^ a k) • kostantFormBasis c' bY s a := by
  rw [kostantFormBasis_apply, kostantFormBasis_apply, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, kostantFormSignEquiv_kostantGenerator]
  exact List.prod_ofFn_smul _ _

/-- **Root-choice transport for the full Kostant form.** For two tables of Chevalley constants on
one datum and signs prescribed on the simple roots of a base, the signs extend to
opposition-invariant signs on all roots, and there is an integral Hopf isomorphism of the Kostant
forms that multiplies each basis vector by the product of the signs of its root factors. -/
theorem exists_kostantFormSignEquiv (c c' : P.ChevalleyConstants) (b : P.Base)
    (ε : b.support → ℤˣ) :
    ∃ (u : ι → ℤˣ) (g : kostantForm E[c] H[c] ≃ₐc[ℤ] kostantForm E[c'] H[c']),
      (∀ i : b.support, u i = ε i) ∧ (∀ i, u (P.reflectionPerm i i) = u i) ∧
      ∀ a, g (kostantFormBasis c bY s a) =
        (∏ k, ((Sum.elim u 1 (s k) : ℤˣ) : ℤ) ^ a k) • kostantFormBasis c' bY s a := by
  obtain ⟨u, ⟨hε, f, hy, hr⟩, -⟩ := existsUnique_exists_lieEquiv c c' b ε
  obtain ⟨hu, -⟩ := (exists_eq_twist_iff_exists_lieEquiv c c' u).2 ⟨f, hy, hr⟩
  exact ⟨u, kostantFormSignEquiv bY f u hy hr, hε, hu,
    kostantFormSignEquiv_kostantFormBasis bY s f u hy hr⟩

/-- **Compatibility with a rational realization.** Let `R` realize the rational Chevalley Lie
algebra of `c` as a Lie algebra `L`, for instance by the normalized frame of
`RootPairing.ChevalleyLieAlgebra.frameHom`. With signs prescribed on the simple roots of a base,
the Kostant form of any table `c'` is isomorphic, as an integral Hopf algebra, to the Kostant form
in `U(L)` of the realized root vectors and Cartan vectors of `bY`, by a map that sends each basis
vector to the image of the basis vector of `c` with the same exponents, multiplied by the product of
the signs of its root factors. -/
theorem exists_kostantFormBialgEquiv_realization {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (R : ℚ ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ⁅ℚ⁆ L) (c' : P.ChevalleyConstants) (b : P.Base)
    (ε : b.support → ℤˣ) :
    ∃ (u : ι → ℤˣ) (g : kostantForm E[c'] H[c'] ≃ₐc[ℤ]
        kostantForm (fun i ↦ R (E[c] i)) (fun j ↦ R (H[c] j))),
      (∀ i : b.support, u i = ε i) ∧ (∀ i, u (P.reflectionPerm i i) = u i) ∧
      ∀ a, (g (kostantFormBasis c' bY s a) : _root_.UniversalEnvelopingAlgebra ℚ L) =
        (∏ k, ((Sum.elim u 1 (s k) : ℤˣ) : ℤ) ^ a k) •
          map ℚ R.toLieHom (kostantFormBasis c bY s a) := by
  obtain ⟨u, g, hε, hu, hg⟩ := exists_kostantFormSignEquiv bY s c' c b ε
  refine ⟨u, g.trans (kostantFormBialgEquiv R _ _), hε, hu, fun a ↦ ?_⟩
  rw [BialgEquiv.trans_apply, coe_kostantFormBialgEquiv_apply, hg, AddSubgroupClass.coe_zsmul,
    map_zsmul]

end Transport

end RootPairing.ChevalleyLieAlgebra
