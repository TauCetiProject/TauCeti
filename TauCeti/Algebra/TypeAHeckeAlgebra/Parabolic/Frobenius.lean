/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace

/-!
# The parabolic Frobenius system of a type-A Hecke algebra

The projection `parabolicExpectation` onto a standard parabolic subalgebra keeps the PBW
coefficients indexed by its subgroup and discards the others. It is a bimodule retraction,
characterized by adjointness for the canonical symmetrizing trace.

For minimal representatives `d` of the left cosets of the parabolic subgroup, the elements
`T_d` and `T_(d⁻¹)` are dual relative to this projection. In particular, the right parabolic
coset coordinates of `x` are `E(T_(d⁻¹) x)`. The two reconstruction formulas exhibit a
Frobenius system for the extension. The resulting equivalence `parabolicFrobeniusEquiv`
identifies the algebra with its parabolic-linear dual, the bimodule input for comparing
induction and coinduction in the finite Hecke tower.

Everything holds over an arbitrary commutative ring and unit parameter, without dividing by
quantum integers, so these formulas also apply at singular specializations.

## References

* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  OUP (2000), Section 8.1, for the canonical symmetrizing trace.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), for parabolic coset bases.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

/-- The PBW projection onto the standard parabolic subalgebra: retain exactly the terms
indexed by its subgroup. -/
noncomputable def parabolicExpectation (J : Set (Fin (n - 1))) :
    TypeAHeckeAlgebra R q n →ₗ[R] parabolic q J := by
  classical
  exact (basisTw q cs).constr R fun w =>
    if h : w ∈ cs.parabolic J then parabolicBasis q cs J ⟨w, h⟩ else 0

open Classical in
/-- The projection retains a parabolic PBW vector and kills every other PBW vector. -/
@[simp]
theorem parabolicExpectation_Tw (J : Set (Fin (n - 1))) (w : W) :
    parabolicExpectation (q := q) cs J (Tw q cs w) =
      if h : w ∈ cs.parabolic J then parabolicBasis q cs J ⟨w, h⟩ else 0 := by
  rw [← coe_basisTw, parabolicExpectation, Module.Basis.constr_basis]

/-- Projection preserves each coordinate indexed by the parabolic subgroup. -/
@[simp]
theorem basisTw_repr_parabolicExpectation (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) (w : cs.parabolic J) :
    (basisTw q cs).repr
        (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n) w =
      (basisTw q cs).repr x w := by
  classical
  have h : (parabolicBasis q cs J).coord w ∘ₗ parabolicExpectation cs J =
      (basisTw q cs).coord w.val := by
    apply (basisTw q cs).ext
    intro v
    simp only [Module.Basis.coord_apply, LinearMap.comp_apply, coe_basisTw,
      parabolicExpectation_Tw]
    split_ifs with hv
    · simp [Module.Basis.repr_self, ← coe_basisTw, Finsupp.single_apply,
        Subtype.ext_iff, eq_comm]
    · rw [map_zero, zero_apply, ← coe_basisTw, Module.Basis.repr_self]
      simp [show (w : W) ≠ v from fun h => hv (h ▸ w.property)]
  simpa only [LinearMap.comp_apply, Module.Basis.coord_apply, parabolicBasis_repr_apply] using
    LinearMap.congr_fun h x

/-- The PBW projection is a retraction of the parabolic inclusion. -/
@[simp]
theorem parabolicExpectation_coe (J : Set (Fin (n - 1))) (a : parabolic (R := R) q J) :
    parabolicExpectation cs J a = a := by
  apply (parabolicBasis q cs J).repr.injective
  ext w
  rw [parabolicBasis_repr_apply, basisTw_repr_parabolicExpectation, parabolicBasis_repr_apply]

/-- The parabolic projection is adjoint to inclusion for the canonical trace pairing. -/
theorem canonicalTrace_mul_parabolicExpectation (J : Set (Fin (n - 1)))
    (a : parabolic (R := R) q J) (x : TypeAHeckeAlgebra R q n) :
    canonicalTrace cs ((a : TypeAHeckeAlgebra R q n) *
        (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n)) =
      canonicalTrace cs ((a : TypeAHeckeAlgebra R q n) * x) := by
  have h : (canonicalTrace (q := q) cs).comp
      ((LinearMap.mulRight R (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n)).comp
        (parabolic q J).val.toLinearMap) =
      (canonicalTrace cs).comp
        ((LinearMap.mulRight R x).comp (parabolic q J).val.toLinearMap) := by
    apply (parabolicBasis q cs J).ext
    intro w
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, coe_parabolicBasis_apply]
    rw [← inv_inv (w : W), canonicalTrace_Tw_inv_mul, canonicalTrace_Tw_inv_mul,
      basisTw_repr_parabolicExpectation cs J x ⟨(w : W)⁻¹, inv_mem w.property⟩]
  exact LinearMap.congr_fun h a

/-- Adjointness for the canonical trace uniquely characterizes the parabolic projection. -/
theorem parabolicExpectation_eq_iff (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) (a : parabolic q J) :
    parabolicExpectation cs J x = a ↔
      ∀ b : parabolic q J,
        canonicalTrace cs ((b : TypeAHeckeAlgebra R q n) * (a : TypeAHeckeAlgebra R q n)) =
        canonicalTrace cs ((b : TypeAHeckeAlgebra R q n) * x) := by
  constructor
  · rintro rfl b
    exact canonicalTrace_mul_parabolicExpectation cs J b x
  · intro h
    apply (parabolicBasis q cs J).repr.injective
    ext w
    have hw := h (parabolicBasis q cs J ⟨(w : W)⁻¹, inv_mem w.property⟩)
    rw [coe_parabolicBasis_apply, canonicalTrace_Tw_inv_mul,
      canonicalTrace_Tw_inv_mul] at hw
    rw [parabolicBasis_repr_apply, basisTw_repr_parabolicExpectation, parabolicBasis_repr_apply]
    exact hw.symm

/-- The projection is linear for left multiplication by the parabolic subalgebra. -/
@[simp]
theorem parabolicExpectation_coe_mul (J : Set (Fin (n - 1))) (a : parabolic (R := R) q J)
    (x : TypeAHeckeAlgebra R q n) :
    parabolicExpectation cs J ((a : TypeAHeckeAlgebra R q n) * x) =
      a * parabolicExpectation cs J x := by
  apply (parabolicExpectation_eq_iff cs J _ _).2
  intro b
  simpa only [Subalgebra.coe_mul, ← mul_assoc] using
    canonicalTrace_mul_parabolicExpectation cs J (b * a) x

/-- The projection is linear for right multiplication by the parabolic subalgebra. -/
@[simp]
theorem parabolicExpectation_mul_coe (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) (a : parabolic q J) :
    parabolicExpectation cs J (x * (a : TypeAHeckeAlgebra R q n)) =
      parabolicExpectation cs J x * a := by
  apply (parabolicExpectation_eq_iff cs J _ _).2
  intro b
  calc
    canonicalTrace cs ((b : TypeAHeckeAlgebra R q n) *
        ((parabolicExpectation cs J x * a : parabolic q J) : TypeAHeckeAlgebra R q n)) =
        canonicalTrace cs (((a * b : parabolic q J) : TypeAHeckeAlgebra R q n) *
          (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n)) := by
      simpa only [Subalgebra.coe_mul, mul_assoc] using
        canonicalTrace_mul_comm cs
          ((b : TypeAHeckeAlgebra R q n) *
            (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n))
          (a : TypeAHeckeAlgebra R q n)
    _ = canonicalTrace cs (((a * b : parabolic q J) : TypeAHeckeAlgebra R q n) * x) :=
      canonicalTrace_mul_parabolicExpectation cs J (a * b) x
    _ = canonicalTrace cs ((b : TypeAHeckeAlgebra R q n) *
        (x * (a : TypeAHeckeAlgebra R q n))) := by
      simpa only [Subalgebra.coe_mul, mul_assoc] using
        canonicalTrace_mul_comm cs (a : TypeAHeckeAlgebra R q n)
          ((b : TypeAHeckeAlgebra R q n) * x)

/-- The projection fixes the identity. -/
@[simp]
theorem parabolicExpectation_one (J : Set (Fin (n - 1))) :
    parabolicExpectation (q := q) cs J 1 = 1 :=
  parabolicExpectation_coe cs J 1

/-- The projection is self-adjoint for the canonical trace pairing. -/
theorem canonicalTrace_parabolicExpectation_mul (J : Set (Fin (n - 1)))
    (x y : TypeAHeckeAlgebra R q n) :
    canonicalTrace cs ((parabolicExpectation cs J x : TypeAHeckeAlgebra R q n) * y) =
      canonicalTrace cs (x * (parabolicExpectation cs J y : TypeAHeckeAlgebra R q n)) := by
  calc
    _ = canonicalTrace cs ((parabolicExpectation cs J x : TypeAHeckeAlgebra R q n) *
        (parabolicExpectation cs J y : TypeAHeckeAlgebra R q n)) :=
      (canonicalTrace_mul_parabolicExpectation cs J _ _).symm
    _ = canonicalTrace cs ((parabolicExpectation cs J y : TypeAHeckeAlgebra R q n) *
        (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n)) :=
      canonicalTrace_mul_comm cs _ _
    _ = canonicalTrace cs ((parabolicExpectation cs J y : TypeAHeckeAlgebra R q n) * x) :=
      canonicalTrace_mul_parabolicExpectation cs J _ _
    _ = _ := canonicalTrace_mul_comm cs _ _

/-- The projection preserves the canonical trace. -/
@[simp]
theorem canonicalTrace_parabolicExpectation (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) :
    canonicalTrace cs (parabolicExpectation cs J x : TypeAHeckeAlgebra R q n) =
      canonicalTrace cs x := by
  simpa using canonicalTrace_mul_parabolicExpectation cs J 1 x

open Classical in
/-- The PBW coset representatives and their inverse-indexed PBW vectors are dual for the
parabolic projection. These are inverse group indices, not inverses of Hecke elements. -/
@[simp]
theorem parabolicExpectation_Tw_inv_mul_Tw (J : Set (Fin (n - 1)))
    (d e : {d : W // cs.IsMinimalCosetRep J d}) :
    parabolicExpectation (q := q) cs J (Tw q cs (d : W)⁻¹ * Tw q cs e) =
      if d = e then 1 else 0 := by
  classical
  apply (parabolicBasis q cs J).repr.injective
  ext v
  have hlen : cs.length ((v : W)⁻¹ * (d : W)⁻¹) =
      cs.length (v : W)⁻¹ + cs.length (d : W)⁻¹ := by
    simpa only [← mul_inv_rev, cs.length_inv, add_comm] using
      cs.length_mul_of_isMinimalCosetRep d.property v.property
  have heq : (v : W)⁻¹ * (d : W)⁻¹ * (e : W) = 1 ↔ d = e ∧ (v : W) = 1 := by
    rw [← mul_inv_rev, inv_mul_eq_one]
    constructor
    · intro h
      have hp := (cs.minimalCosetRepProdParabolicEquiv J).injective
        (show cs.minimalCosetRepProdParabolicEquiv J (d, v) =
          cs.minimalCosetRepProdParabolicEquiv J (e, 1) from by simpa using h)
      exact ⟨congrArg Prod.fst hp, congrArg (fun p => (p.2 : W)) hp⟩
    · rintro ⟨rfl, hv⟩
      simp [hv]
  rw [parabolicBasis_repr_apply, basisTw_repr_parabolicExpectation,
    ← canonicalTrace_Tw_inv_mul,
    ← mul_assoc, Tw_mul_Tw cs hlen, canonicalTrace_Tw_mul_Tw]
  simp only [heq]
  by_cases hde : d = e
  · simp only [hde, ite_true, parabolicBasis_repr_apply]
    rw [← canonicalTrace_Tw_inv_mul cs (v : W)]
    simp
  · simp [hde]

/-- The right parabolic coset coordinate of `x` at `d` is obtained by multiplying by
`T_(d⁻¹)` on the left and then applying the PBW projection. -/
theorem parabolicCosetEquivRight_symm_apply (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (parabolicCosetEquivRight q cs J).symm x d =
      parabolicExpectation cs J (Tw q cs (d : W)⁻¹ * x) := by
  classical
  have h : FunLike.evalLinearMap _ _ d ∘ₗ (parabolicCosetEquivRight q cs J).symm.toLinearMap =
      parabolicExpectation cs J ∘ₗ LinearMap.mulLeft R (Tw q cs (d : W)⁻¹) := by
    apply (basisTw q cs).ext
    intro w
    obtain ⟨⟨e, v⟩, rfl⟩ := (cs.minimalCosetRepProdParabolicEquiv J).surjective w
    simp only [cs.minimalCosetRepProdParabolicEquiv_apply, coe_basisTw,
      ← Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep e.property v.property)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mulLeft_apply, FunLike.evalLinearMap_apply]
    rw [← coe_parabolicBasis_apply cs J v, parabolicCosetEquivRight_symm_Tw_mul,
      ← mul_assoc, parabolicExpectation_mul_coe, parabolicExpectation_Tw_inv_mul_Tw]
    by_cases hde : d = e <;> simp [hde]
  exact LinearMap.congr_fun h x

open Classical in
/-- The first Frobenius reconstruction formula: the relative dual vectors extract the
coefficients of the right parabolic coset basis. -/
theorem sum_Tw_mul_parabolicExpectation [Fintype W] (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) :
    (∑ d : {d : W // cs.IsMinimalCosetRep J d},
      Tw q cs d * (parabolicExpectation cs J (Tw q cs (d : W)⁻¹ * x) :
        TypeAHeckeAlgebra R q n)) = x := by
  classical
  have h := parabolicCosetEquivRight_apply cs J ((parabolicCosetEquivRight q cs J).symm x)
  rw [LinearEquiv.apply_symm_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simpa only [parabolicCosetEquivRight_symm_apply] using h.symm

open Classical in
/-- The second Frobenius reconstruction formula, with the relative coefficients on the left.
Together with `sum_Tw_mul_parabolicExpectation`, this gives the two dual-basis identities. -/
theorem sum_parabolicExpectation_mul_Tw_inv [Fintype W] (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) :
    (∑ d : {d : W // cs.IsMinimalCosetRep J d},
      (parabolicExpectation cs J (x * Tw q cs d) : TypeAHeckeAlgebra R q n) *
        Tw q cs (d : W)⁻¹) = x := by
  classical
  let z := ∑ d : {d : W // cs.IsMinimalCosetRep J d},
    (parabolicExpectation cs J (x * Tw q cs d) : TypeAHeckeAlgebra R q n) *
      Tw q cs (d : W)⁻¹
  have hz (y : TypeAHeckeAlgebra R q n) :
      canonicalTrace cs (z * y) = canonicalTrace cs (x * y) := by
    dsimp only [z]
    rw [Finset.sum_mul, map_sum]
    conv_rhs => rw [← sum_Tw_mul_parabolicExpectation cs J y, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, canonicalTrace_parabolicExpectation_mul, mul_assoc]
  exact sub_eq_zero.mp <| (forall_canonicalTrace_mul_eq_zero_iff cs (z - x)).mp
    (fun y => by rw [sub_mul, map_sub, hz, sub_self])

private noncomputable def parabolicTracePairing (J : Set (Fin (n - 1))) :
    TypeAHeckeAlgebra R q n →ₗ[R]
      (TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) where
  toFun x :=
    { toFun := fun y => parabolicExpectation cs J (y * x)
      map_add' := fun y z => by simp only [add_mul, map_add]
      map_smul' := fun a y => by
        simp only [Subalgebra.smul_def, smul_eq_mul, mul_assoc,
          parabolicExpectation_coe_mul, RingHom.id_apply] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_add, map_add, LinearMap.add_apply]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

open Classical in
private noncomputable def parabolicTracePairingInverse [Fintype W]
    (J : Set (Fin (n - 1))) :
    (TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) →ₗ[R]
      TypeAHeckeAlgebra R q n where
  toFun f := ∑ d : {d : W // cs.IsMinimalCosetRep J d},
    Tw q cs d * (f (Tw q cs (d : W)⁻¹) : TypeAHeckeAlgebra R q n)
  map_add' f g := by
    simp only [LinearMap.add_apply, Subalgebra.coe_add, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [LinearMap.smul_apply, Subalgebra.coe_smul, mul_smul_comm,
      Finset.smul_sum, RingHom.id_apply]

open Classical in
private theorem parabolicTracePairingInverse_apply [Fintype W] (J : Set (Fin (n - 1)))
    (f : TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) :
    parabolicTracePairingInverse cs J f =
      ∑ d : {d : W // cs.IsMinimalCosetRep J d},
        Tw q cs d * (f (Tw q cs (d : W)⁻¹) : TypeAHeckeAlgebra R q n) := (rfl)

private theorem parabolicTracePairing_inverse [Fintype W] (J : Set (Fin (n - 1)))
    (f : TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) :
    parabolicTracePairing cs J (parabolicTracePairingInverse cs J f) = f := by
  classical
  apply LinearMap.ext
  intro y
  simp only [parabolicTracePairing, LinearMap.coe_mk, AddHom.coe_mk,
    parabolicTracePairingInverse_apply, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← sum_parabolicExpectation_mul_Tw_inv cs J y, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc, parabolicExpectation_mul_coe]
  simpa only [Subalgebra.smul_def, smul_eq_mul] using
    (f.map_smul (parabolicExpectation cs J (y * Tw q cs d)) (Tw q cs (d : W)⁻¹)).symm

private theorem parabolicTracePairing_inverse_left [Fintype W] (J : Set (Fin (n - 1)))
    (x : TypeAHeckeAlgebra R q n) :
    parabolicTracePairingInverse cs J (parabolicTracePairing cs J x) = x := by
  rw [parabolicTracePairingInverse_apply]
  exact sum_Tw_mul_parabolicExpectation cs J x

/-- Frobenius duality for a standard parabolic subalgebra. It sends `x` to the
parabolic-linear map `y ↦ E(y x)`; the inverse is computed by the relative dual coset basis. -/
noncomputable def parabolicFrobeniusEquiv [Fintype W] (J : Set (Fin (n - 1))) :
    TypeAHeckeAlgebra R q n ≃ₗ[R]
      (TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) :=
  LinearEquiv.ofLinearMap (parabolicTracePairing cs J) (parabolicTracePairingInverse cs J)
    (LinearMap.ext (parabolicTracePairing_inverse cs J))
    (LinearMap.ext (parabolicTracePairing_inverse_left cs J))

/-- Evaluation of Frobenius duality is multiplication followed by the parabolic projection. -/
@[simp]
theorem parabolicFrobeniusEquiv_apply [Fintype W] (J : Set (Fin (n - 1)))
    (x y : TypeAHeckeAlgebra R q n) :
    parabolicFrobeniusEquiv cs J x y = parabolicExpectation cs J (y * x) :=
  (rfl)

open Classical in
/-- The inverse of Frobenius duality expands a parabolic-linear functional in the dual
coset basis. -/
theorem parabolicFrobeniusEquiv_symm_apply [Fintype W] (J : Set (Fin (n - 1)))
    (f : TypeAHeckeAlgebra R q n →ₗ[parabolic q J] parabolic q J) :
    (parabolicFrobeniusEquiv cs J).symm f =
      ∑ d : {d : W // cs.IsMinimalCosetRep J d},
        Tw q cs d * (f (Tw q cs (d : W)⁻¹) : TypeAHeckeAlgebra R q n) :=
  parabolicTracePairingInverse_apply cs J f

end TauCeti.TypeAHeckeAlgebra
