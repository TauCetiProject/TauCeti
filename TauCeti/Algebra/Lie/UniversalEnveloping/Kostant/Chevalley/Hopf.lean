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
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootNormalization
import TauCeti.Algebra.Module.Submodule.Lattice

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
* An integral Lie isomorphism between the Chevalley Lie algebras of two tables that fixes `Y` and
  multiplies the root vectors by signs restricts to a Hopf isomorphism that sends each basis vector
  to a signed basis vector. With prescribed signs on the simple roots of a base, such an
  isomorphism exists for any two tables. It can be composed with a rational realization of the Lie
  algebra, such as `TauCeti.IsChevalleySystem.fullFrameEquiv` over `ℚ`. This lifts to Kostant
  forms the comparison of integral frames with prescribed signs
  `RootPairing.ChevalleyLieAlgebra.exists_frameLatticeEquiv`.

Two enumerations `s` give two bases of the same Kostant form, compared by the integral change of
coordinates `RootPairing.ChevalleyLieAlgebra.kostantFormOrderChange`. Two bases of `Y` give Cartan
families with the same integral span, hence the same Kostant form by
`TauCeti.UniversalEnvelopingAlgebra.kostantForm_eq_of_cartan_span_eq`, and
`TauCeti.UniversalEnvelopingAlgebra.kostantFormBialgEquivOfEq` identifies their Hopf structures.

## Main results

* `RootPairing.ChevalleyLieAlgebra.comul_kostantFormBasis`,
  `RootPairing.ChevalleyLieAlgebra.counit_kostantFormBasis` and
  `RootPairing.ChevalleyLieAlgebra.antipode_kostantFormBasis`: the Hopf operations on the basis.
* `RootPairing.ChevalleyLieAlgebra.pbwKostantLatticeCoalgEquiv`: the coalgebra comparison with the
  mixed PBW lattice.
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

/-- **The coproduct of the integral PBW basis.** Each exponent splits independently into two parts
with coefficient one, and both tensor legs keep the order of the enumeration. -/
theorem comul_kostantFormBasis (a : Fin r → ℕ) :
    Coalgebra.comul (R := ℤ) (kostantFormBasis c bY s a) =
      ∑ p ∈ Fintype.piFinset (fun k ↦ Finset.antidiagonal (a k)),
        kostantFormBasis c bY s (fun k ↦ (p k).1) ⊗ₜ[ℤ]
          kostantFormBasis c bY s (fun k ↦ (p k).2) := by
  simp only [kostantFormBasis_apply, kostantForm_comul, AlgHom.toLinearMap_apply]
  exact kostantFormComul_prod_ofFn_generator _ _ s a

/-- **The counit of the integral PBW basis** is one at the zero exponent and zero elsewhere.
This is a `simp↓` rule, so that it fires before `kostantFormBasis_apply` expands the vector. -/
@[simp↓]
theorem counit_kostantFormBasis (a : Fin r → ℕ) :
    Coalgebra.counit (R := ℤ) (kostantFormBasis c bY s a) = if a = 0 then 1 else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [kostantForm_counit, AlgHom.toLinearMap_apply, intCast_kostantFormCounit_apply,
    coe_kostantFormBasis_eq_coe_pbwKostantLatticeBasis,
    ← Basis.intCast_counit_pbwKostantLattice, Basis.counit_pbwKostantLatticeBasis]

/-- The inclusion of the mixed PBW lattice of the enumerated basis in its Kostant form is
bijective. -/
private theorem pbwKostantLatticeToKostantForm_enumeratedBasis_bijective :
    Function.Bijective
      ((enumeratedBasis c bY s).pbwKostantLatticeToKostantForm {k | (s k).isRight}) := by
  refine ⟨Basis.pbwKostantLatticeToKostantForm_injective _ _, ?_⟩
  rintro ⟨x, hx⟩
  refine ⟨⟨x, ?_⟩, Subtype.ext (Basis.coe_pbwKostantLatticeToKostantForm _ _ _)⟩
  rwa [pbwKostantLattice_enumeratedBasis, AddSubgroup.mem_toIntSubmodule,
    Subring.mem_toAddSubgroup, ← kostantForm_enumeratedBasis c bY s]

/-- The mixed PBW lattice of the enumerated Chevalley basis, with its coalgebra
`Module.Basis.pbwKostantLatticeCoalgebra`, is the Kostant form with the coalgebra of its Hopf
algebra structure: the inclusion `Module.Basis.pbwKostantLatticeToKostantForm` is a coalgebra
equivalence. -/
noncomputable def pbwKostantLatticeCoalgEquiv :
    (enumeratedBasis c bY s).pbwKostantLattice {k | (s k).isRight} ≃ₗc[ℤ]
      kostantForm E[c] H[c] :=
  (CoalgEquiv.ofBijective (pbwKostantLatticeToKostantForm_enumeratedBasis_bijective c bY s)).trans
    (kostantFormBialgEquivOfEq _ _ (kostantForm_enumeratedBasis c bY s)).toCoalgEquiv

/-- The coalgebra comparison is the identity on underlying elements of the enveloping algebra. -/
@[simp]
theorem coe_pbwKostantLatticeCoalgEquiv_apply
    (x : (enumeratedBasis c bY s).pbwKostantLattice {k | (s k).isRight}) :
    (pbwKostantLatticeCoalgEquiv c bY s x : U) = x := by
  simp [pbwKostantLatticeCoalgEquiv]

/-- The inverse of the coalgebra comparison is the identity on underlying elements of the
enveloping algebra. -/
@[simp]
theorem coe_pbwKostantLatticeCoalgEquiv_symm_apply (y : kostantForm E[c] H[c]) :
    ((pbwKostantLatticeCoalgEquiv c bY s).symm y : U) = y := by
  rw [← coe_pbwKostantLatticeCoalgEquiv_apply c bY s, CoalgEquiv.apply_symm_apply]

/-- The coalgebra comparison sends the mixed PBW basis to the integral basis of the Kostant
form. -/
@[simp]
theorem pbwKostantLatticeCoalgEquiv_pbwKostantLatticeBasis (a : Fin r → ℕ) :
    pbwKostantLatticeCoalgEquiv c bY s
        ((enumeratedBasis c bY s).pbwKostantLatticeBasis {k | (s k).isRight} a) =
      kostantFormBasis c bY s a :=
  Subtype.ext <| by
    rw [coe_pbwKostantLatticeCoalgEquiv_apply, coe_kostantFormBasis_eq_coe_pbwKostantLatticeBasis]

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

end Hopf

/-! ### Transport between tables of Chevalley constants -/

section Transport

variable {c c' : P.ChevalleyConstants} (bY : Basis J ℤ Y) {r : ℕ} (s : Fin r ≃ ι ⊕ J)
  (f : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c') (u : ι → ℤˣ)
  (hy : ∀ y, f (cartan c y) = cartan c' y) (hr : ∀ i, f (root c i) = (u i : ℤ) • root c' i)

-- The root vectors and the Cartan vectors of `bY` of a table, in the rational Lie algebra.
local notation "E[" c "]" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H[" c "]" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

include hr in
/-- The rational extension of `f` multiplies the root vectors by the signs `u`. -/
private theorem baseChange_root (i : ι) :
    LieEquiv.baseChange ℚ f (E[c] i) = (u i : ℤ) • E[c'] i := by
  rw [LieEquiv.baseChange_tmul, hr, TensorProduct.tmul_smul]

include hy in
/-- The rational extension of `f` fixes the Cartan vectors. -/
private theorem baseChange_cartan (j : J) : LieEquiv.baseChange ℚ f (H[c] j) = H[c'] j := by
  rw [LieEquiv.baseChange_tmul, hy]

/-- **Transport of the Kostant form along a change of signs.** An integral Lie isomorphism between
the Chevalley Lie algebras of two tables of Chevalley constants that fixes `Y` and multiplies each
root vector by a sign restricts to an integral Hopf isomorphism of their Kostant forms. -/
noncomputable def kostantFormSignEquiv :
    kostantForm E[c] H[c] ≃ₐc[ℤ] kostantForm E[c'] H[c'] :=
  (kostantFormBialgEquiv (LieEquiv.baseChange ℚ f) E[c] H[c]).trans
    (kostantFormBialgEquivOfEq _ _ <| (map_kostantForm _ _ _).symm.trans <|
      map_kostantForm_of_root_units (LieEquiv.baseChange ℚ f).toLieHom E[c] H[c] E[c'] H[c'] id id
        u 1 Function.surjective_id Function.surjective_id (baseChange_root f u hr) (by simp [hy]))

/-- The transport acts by the enveloping-algebra map of the rational extension of `f`. -/
@[simp]
theorem coe_kostantFormSignEquiv_apply (x : kostantForm E[c] H[c]) :
    (kostantFormSignEquiv bY f u hy hr x :
        _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c')) =
      map ℚ (LieEquiv.baseChange ℚ f).toLieHom x := by
  simp [kostantFormSignEquiv]

/-- The inverse transport acts by the enveloping-algebra map of the rational extension of the
inverse of `f`. -/
@[simp]
theorem coe_kostantFormSignEquiv_symm_apply (y : kostantForm E[c'] H[c']) :
    ((kostantFormSignEquiv bY f u hy hr).symm y :
        _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
      map ℚ (LieEquiv.baseChange ℚ f).symm.toLieHom y := by
  obtain ⟨x, rfl⟩ := EquivLike.surjective (kostantFormSignEquiv bY f u hy hr) y
  rw [BialgEquiv.symm_apply_apply, coe_kostantFormSignEquiv_apply, ← coe_kostantFormEquiv_apply,
    ← coe_kostantFormEquiv_symm_apply, RingEquiv.symm_apply_apply]

/-- The transport multiplies a root divided power of degree `n` by the `n`-th power of the sign
of its root, and fixes the toral binomials. -/
theorem kostantFormSignEquiv_kostantGenerator (p : ι ⊕ J) (n : ℕ) :
    kostantFormSignEquiv bY f u hy hr (kostantGenerator E[c] H[c] p n) =
      ((Sum.elim u 1 p : ℤˣ) : ℤ) ^ n • kostantGenerator E[c'] H[c'] p n := by
  apply Subtype.ext
  rw [coe_kostantFormSignEquiv_apply, AddSubgroupClass.coe_zsmul]
  rcases p with i | j
  · rw [coe_kostantGenerator_inl, coe_kostantGenerator_inl, Associative.map_dividedPower,
      map_ι, LieEquiv.coe_toLieHom, baseChange_root f u hr, map_zsmul,
      Associative.dividedPower_zsmul, Sum.elim_inl]
  · rw [coe_kostantGenerator_inr, coe_kostantGenerator_inr, Ring.map_choose, map_ι,
      LieEquiv.coe_toLieHom, baseChange_cartan bY f hy, Sum.elim_inr, Pi.one_apply,
      Units.val_one, one_pow, one_smul]

/-- **The transport of the integral PBW basis.** A basis vector is sent to the basis vector with
the same exponents, multiplied by a product of signs: a root of sign `u` with exponent `n`
contributes `u ^ n`, and each toral factor contributes `1`. -/
theorem kostantFormSignEquiv_kostantFormBasis (a : Fin r → ℕ) :
    kostantFormSignEquiv bY f u hy hr (kostantFormBasis c bY s a) =
      (∏ k, ((Sum.elim u 1 (s k) : ℤˣ) : ℤ) ^ a k) • kostantFormBasis c' bY s a := by
  rw [kostantFormBasis_apply, kostantFormBasis_apply, map_list_prod, List.map_ofFn,
    ← List.prod_ofFn, List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map]
  simp only [Function.comp_def, kostantFormSignEquiv_kostantGenerator]
  exact List.prod_hom₂ _ (· • ·) (fun _ _ _ _ ↦ (smul_mul_smul_comm _ _ _ _).symm)
    (one_smul _ _) _ _

/-- **Root-choice transport for the full Kostant form.** For two tables of Chevalley constants on
one datum and signs prescribed on the simple roots of a base, the signs extend to
opposition-invariant signs on all roots, and there is an integral Hopf isomorphism of the Kostant
forms that multiplies each basis vector by a product of signs: a root of sign `u` with exponent `n`
contributes `u ^ n`, and each toral factor contributes `1`. -/
theorem exists_kostantFormSignEquiv (c c' : P.ChevalleyConstants) (b : P.Base)
    (ε : b.support → ℤˣ) :
    ∃ (u : ι → ℤˣ) (g : kostantForm E[c] H[c] ≃ₐc[ℤ] kostantForm E[c'] H[c']),
      (∀ i : b.support, u i = ε i) ∧ (∀ i, u (P.reflectionPerm i i) = u i) ∧
      ∀ a, g (kostantFormBasis c bY s a) =
        (∏ k, ((Sum.elim u 1 (s k) : ℤˣ) : ℤ) ^ a k) • kostantFormBasis c' bY s a := by
  obtain ⟨u, ⟨hε, hu, rfl⟩, -⟩ := c.existsUnique_eq_twist c' b ε
  exact ⟨u, kostantFormSignEquiv bY (twistLieEquiv c u hu).symm u (twistLieEquiv_symm_cartan c u hu)
    (twistLieEquiv_symm_root c u hu), hε, hu, kostantFormSignEquiv_kostantFormBasis bY s _ _ _ _⟩

/-- **Compatibility with a rational realization.** Let `R` realize the rational Chevalley Lie
algebra of `c` as a Lie algebra `L`, for instance `TauCeti.IsChevalleySystem.fullFrameEquiv` over
`ℚ`. With signs prescribed on the simple roots of a base, the Kostant form of any table `c'` is
isomorphic, as an integral Hopf algebra, to the Kostant form in `U(L)` of the realized root vectors
and Cartan vectors of `bY`. The isomorphism sends each basis vector to the image of the basis vector
of `c` with the same exponents, multiplied by a product of signs: a root of sign `u` with exponent
`n` contributes `u ^ n`, and each toral factor contributes `1`.

This is the analogue for Kostant forms of the comparison
`RootPairing.ChevalleyLieAlgebra.exists_frameLatticeEquiv` of integral frames with prescribed
signs. -/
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
