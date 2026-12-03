/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.GroupTheory.OrderOfElement.PPart.Section
public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Examples: Brauer characters of `𝔽₂[C₃]`, which `𝔽₂` does not split

Over `𝔽₂`, the cyclic group `C₃ = ⟨r⟩` has the two-dimensional representation `𝔽₄` with `r`
acting by multiplication by a root `α` of `X² + X + 1`; in the basis `1, α` this is the matrix
`TauCeti.Examples.BrauerCharacterNonSplit.mulAlpha`. It is irreducible over `𝔽₂`
(`isIrreducible_mulAlphaRep`): no nonzero vector spans a line stable under `r`.

`𝔽₂` contains no primitive cube root of unity, so the Brauer character of this module is read on
its scalar extension to a field `K` that has one, for instance `𝔽₄`. There `r` and `r²` have
characteristic polynomial `X² + X + 1`, whose roots are the two primitive cube roots of unity of
`K`, so for every `τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L` into a domain `L` the Brauer
character takes the values `2, −1, −1` at `1, r, r²` (`brauerCharacter_baseChange_mulAlphaRep`).
The trivial module has Brauer character `1, 1, 1`.

These two functions are linearly independent when `3 ≠ 0` in `L`, for instance for `L = ℂ`, but
they span a plane in the three-dimensional space of functions on `C₃`
(`linearIndependent_brauerCharacters`, `finrank_span_brauerCharacters_lt`): without a splitting
field these Brauer characters are independent but do not form a basis.

The trivial module and `𝔽₄` are all the simple `𝔽₂[C₃]`-modules
(`nonempty_equiv_trivial_or_mulAlphaRep`), and they are not isomorphic
(`not_nonempty_equiv_trivial_mulAlphaRep`). Against them, `C₃` has three `2`-regular classes
(`card_pRegularConjClasses_two`): two simple modules for three classes, so the count of simple
modules by `p`-regular classes needs a splitting field.
-/

public section

open Module Polynomial

namespace TauCeti.Examples.BrauerCharacterNonSplit

open _root_.Representation

/-- The cyclic group `C₃` of order `3`. -/
abbrev C₃ : Type := Multiplicative (ZMod 3)

/-- The generator `r` of `C₃`. -/
abbrev r : C₃ := Multiplicative.ofAdd 1

/-- Multiplication by `α` on `𝔽₄ = 𝔽₂[α]`, `α² = α + 1`, in the basis `1, α`. -/
def mulAlpha : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- `mulAlpha` has order dividing `3`, so its powers indexed by `C₃` multiply as `C₃` does. -/
private theorem mulAlpha_pow_mul (a b : C₃) :
    mulAlpha ^ (Multiplicative.toAdd (a * b)).val =
      mulAlpha ^ (Multiplicative.toAdd a).val * mulAlpha ^ (Multiplicative.toAdd b).val := by
  revert a b
  unfold mulAlpha
  decide

/-- The representation of `C₃` on `𝔽₂²` in which `r` acts by `mulAlpha`: the module `𝔽₄` with `r`
acting by multiplication by `α`. -/
noncomputable def mulAlphaRep : Representation (ZMod 2) C₃ (Fin 2 → ZMod 2) where
  toFun g := Matrix.mulVecLin (mulAlpha ^ (Multiplicative.toAdd g).val)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    rw [mulAlpha_pow_mul, Matrix.mulVecLin_mul, Module.End.mul_eq_comp]

/-- The element `g` acts by the `g`-th power of `mulAlpha`. -/
theorem mulAlphaRep_apply (g : C₃) :
    mulAlphaRep g = Matrix.mulVecLin (mulAlpha ^ (Multiplicative.toAdd g).val) :=
  (rfl)

/-- The generator `r` acts by `mulAlpha`. -/
theorem mulAlphaRep_r : mulAlphaRep r = Matrix.mulVecLin mulAlpha := by
  rw [mulAlphaRep_apply, toAdd_ofAdd, ZMod.val_one, pow_one]

/-- Every nonzero vector of `𝔽₂²` and its image under `r` span `𝔽₂²`. -/
private theorem exists_eq_add_mulVec (v : Fin 2 → ZMod 2) (hv : v ≠ 0) (w : Fin 2 → ZMod 2) :
    ∃ a b : ZMod 2, a • v + b • mulAlpha.mulVec v = w := by
  revert v w
  unfold mulAlpha
  decide

/-- **The module `𝔽₄` is a simple `𝔽₂[C₃]`-module**: a nonzero invariant subspace contains a
nonzero `v` and `r v`, which span `𝔽₂²`. -/
theorem isIrreducible_mulAlphaRep :
    Representation.IsIrreducible (k := ZMod 2) (G := C₃) (V := Fin 2 → ZMod 2) mulAlphaRep := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    rw [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at h'
    exact bot_ne_top h'
  · by_cases hW : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (hW.trans Subrepresentation.toSubmodule_bot.symm))
    · right
      obtain ⟨v, hvW, hv⟩ := W.toSubmodule.ne_bot_iff.1 hW
      have hrv : mulAlpha.mulVec v ∈ W.toSubmodule := by
        have := W.apply_mem_toSubmodule r hvW
        rwa [mulAlphaRep_r, Matrix.mulVecLin_apply] at this
      refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun w _ ↦ ?_)
      obtain ⟨a, b, rfl⟩ := exists_eq_add_mulVec v hv w
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem a hvW) (W.toSubmodule.smul_mem b hrv)

/-- The characteristic polynomial of a nonidentity element of `C₃` on `𝔽₂²` is `X² + X + 1`. -/
theorem charpoly_mulAlphaRep {g : C₃} (hg : g ≠ 1) :
    (mulAlphaRep g).charpoly = X ^ 2 + X + 1 := by
  have htr : (mulAlpha ^ (Multiplicative.toAdd g).val).trace = 1 := by
    revert g; unfold mulAlpha; decide
  have hdet : (mulAlpha ^ (Multiplicative.toAdd g).val).det = 1 := by
    revert g; unfold mulAlpha; decide
  rw [mulAlphaRep_apply, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two, htr, hdet, map_one,
    one_mul, CharTwo.sub_eq_add]

/-- Every element of `C₃` cubes to `1`. -/
private theorem orderOf_dvd_three (g : C₃) : orderOf g ∣ 3 :=
  orderOf_dvd_of_pow_eq_one (by revert g; decide)

/-- Every element of `C₃` is `2`-regular. -/
private theorem coprime_two_orderOf (g : C₃) : Nat.Coprime 2 (orderOf g) :=
  (Nat.coprime_primes Nat.prime_two Nat.prime_three |>.2 (by decide)).coprime_dvd_right
    (orderOf_dvd_three g)

variable {K L : Type*} [Field K] [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3]
  [CommRing L] [IsDomain L] (τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L)

/-- **The Brauer character of `𝔽₄` read on its scalar extension** to a field `K` with a primitive
cube root of unity is `2` at `1` and `-1` at `r` and `r²`: the roots of `X² + X + 1` in `K` are the
cube roots of unity other than `1`, and their lifts to `L` sum to `0 - 1`. -/
theorem brauerCharacter_baseChange_mulAlphaRep (g : C₃) :
    (mulAlphaRep.baseChange K).brauerCharacter 2 τ g = if g = 1 then 2 else -1 := by
  split_ifs with hg
  · subst hg
    rw [brauerCharacter_one, finrank_baseChange, finrank_fin_fun, Nat.cast_ofNat]
  rw [brauerCharacter_of_coprime 2 τ _ (coprime_two_orderOf g), baseChange_apply,
    LinearMap.charpoly_baseChange, charpoly_mulAlphaRep hg]
  have hpoly : (X ^ 2 + X + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) K) =
      ∑ k ∈ Finset.range 3, X ^ k := by
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h := TauCeti.sum_map_rootsOfUnityLift_nthRoots_one τ (d := 3) dvd_rfl
  rw [nthRoots_one_eq_cons_roots_sum_range_X_pow three_ne_zero, ← hpoly] at h
  simpa [TauCeti.rootsOfUnityLift_one, eq_neg_iff_add_eq_zero, add_comm] using h

omit [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3] [IsDomain L] in
/-- The trivial module has Brauer character `1` everywhere. -/
theorem brauerCharacter_trivial (g : C₃) :
    (ofLinearCharacter (1 : C₃ →* Kˣ)).brauerCharacter 2 τ g = 1 := by
  rw [brauerCharacter_ofLinearCharacter 2 τ _ (coprime_two_orderOf g), MonoidHom.one_apply,
    Units.val_one, TauCeti.rootsOfUnityLift_one]

/-- The values `(1, 1, 1)` and `(2, −1, −1)` on `1, r, r²` of the Brauer characters of the trivial
module and of `𝔽₄` (see `brauerCharacters_zero`, `brauerCharacters_one`). -/
def brauerCharacters : Fin 2 → C₃ → L :=
  ![fun _ ↦ 1, fun g ↦ if g = 1 then 2 else -1]

omit [Algebra (ZMod 2) K] [HasEnoughRootsOfUnity K 3] [IsDomain L] in
/-- The first of `brauerCharacters` is the Brauer character of the trivial module. -/
theorem brauerCharacters_zero :
    brauerCharacters 0 = (ofLinearCharacter (1 : C₃ →* Kˣ)).brauerCharacter 2 τ := by
  ext g
  rw [brauerCharacters, Matrix.cons_val_zero, brauerCharacter_trivial]

/-- The second of `brauerCharacters` is the Brauer character of `𝔽₄`, read on its scalar
extension to `K`. -/
theorem brauerCharacters_one :
    brauerCharacters 1 = (mulAlphaRep.baseChange K).brauerCharacter 2 τ := by
  ext g
  rw [brauerCharacters, Matrix.cons_val_one, Matrix.cons_val_zero,
    brauerCharacter_baseChange_mulAlphaRep]

/-- **The Brauer characters of the trivial module and of `𝔽₄` are linearly independent** when
`3 ≠ 0` in `L`. -/
theorem linearIndependent_brauerCharacters {L : Type*} [CommRing L] [NoZeroDivisors L]
    (h3 : (3 : L) ≠ 0) :
    LinearIndependent L (brauerCharacters (L := L)) := by
  rw [brauerCharacters, LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s + t * 2 = 0 := by
    have := congrFun hst 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa using this
  have hr : s - t = 0 := by
    have := congrFun hst r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [show r ≠ 1 by decide, ite_false, mul_one, mul_neg] at this
    linear_combination this
  have ht : 3 * t = 0 := by linear_combination h1 - hr
  have ht0 : t = 0 := (mul_eq_zero.1 ht).resolve_left h3
  exact ⟨by linear_combination hr + ht0, ht0⟩

/-- **They do not span**: the two Brauer characters span a subspace of dimension less than `3`,
the dimension of the functions on `C₃`, so they are not a basis. -/
theorem finrank_span_brauerCharacters_lt {L : Type*} [CommRing L] [Nontrivial L] :
    finrank L (Submodule.span L (Set.range (brauerCharacters (L := L)))) < finrank L (C₃ → L) := by
  calc finrank L (Submodule.span L (Set.range (brauerCharacters (L := L))))
      ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ < finrank L (C₃ → L) := by simp

/-! ### The simple `𝔽₂[C₃]`-modules -/

/-- Every element of `C₃` is a power of `r`. -/
private theorem r_pow_val_toAdd (g : C₃) : r ^ (Multiplicative.toAdd g).val = g := by
  revert g
  decide

/-- A representation of `C₃` is determined by the action of `r`: `g` acts by its power. -/
private theorem apply_eq_pow {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (σ : Representation (ZMod 2) C₃ V) (g : C₃) : σ g = σ r ^ (Multiplicative.toAdd g).val := by
  rw [← map_pow, r_pow_val_toAdd]

/-- The linear map `𝔽₂² → V` sending the standard basis to `v` and `T v`. In the cyclic basis
`v, T v` of an irreducible module on which `T = σ r` fixes no nonzero vector, it carries
`mulAlpha` to `T`. -/
private noncomputable def cyclicMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (v : V) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] V :=
  (Pi.basisFun (ZMod 2) (Fin 2)).constr (ZMod 2) ![v, T v]

private theorem cyclicMap_single_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (v : V) : cyclicMap T v (Pi.single 0 1) = v := by
  simp [cyclicMap]

private theorem cyclicMap_single_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (v : V) : cyclicMap T v (Pi.single 1 1) = T v := by
  simp [cyclicMap]

/-- If `T (T v) = v + T v`, then `cyclicMap T v` carries `mulAlpha` to `T`. -/
private theorem comp_cyclicMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (v : V) (hv : T (T v) = v + T v) :
    T ∘ₗ cyclicMap T v = cyclicMap T v ∘ₗ Matrix.mulVecLin mulAlpha := by
  refine (Pi.basisFun (ZMod 2) (Fin 2)).ext fun i ↦ ?_
  fin_cases i
  · have h : mulAlpha.mulVec (Pi.single 0 1) = Pi.single 1 1 := by
      unfold mulAlpha
      decide
    simp [h, cyclicMap_single_zero, cyclicMap_single_one]
  · have h : mulAlpha.mulVec (Pi.single 1 1) = Pi.single 0 1 + Pi.single 1 1 := by
      unfold mulAlpha
      decide
    simp [h, map_add, cyclicMap_single_zero, cyclicMap_single_one, hv]

/-- A nonzero intertwining map between irreducible representations is an equivalence. -/
private theorem nonempty_equiv_of_ne_zero {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} [ρ.IsIrreducible] [σ.IsIrreducible] (f : IntertwiningMap ρ σ)
    (hf : f ≠ 0) : Nonempty (σ.Equiv ρ) :=
  ⟨(f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)).symm⟩

/-- **The simple `𝔽₂[C₃]`-modules are the trivial module and `𝔽₄`.** Let `T` be the action of
`r` on an irreducible representation, so `T³ = 1`. If `T` fixes a nonzero vector `v`, then `C₃`
fixes the line through `v`, which is everything, and the representation is trivial. Otherwise,
for every `v`, the vector `T² v + T v + v` is fixed by `T`, so it vanishes; then `T² v = v + T v`
in characteristic `2`, and `v, T v` span a copy of `𝔽₄` with `r` acting by `α`. -/
theorem nonempty_equiv_trivial_or_mulAlphaRep {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {σ : Representation (ZMod 2) C₃ V} (hσ : σ.IsIrreducible) :
    Nonempty (σ.Equiv (trivial (ZMod 2) C₃ (ZMod 2))) ∨ Nonempty (σ.Equiv mulAlphaRep) := by
  let := hσ
  have := hσ.nontrivial
  have h3 (w : V) : σ r (σ r (σ r w)) = w := by
    have h : σ r ^ 3 = 1 := by rw [← map_pow, show r ^ 3 = 1 by decide, map_one]
    simpa [pow_succ, mul_apply_eq_comp] using LinearMap.congr_fun h w
  by_cases hfix : ∃ v : V, v ≠ 0 ∧ σ r v = v
  · obtain ⟨v, hv, hrv⟩ := hfix
    have hgv (g : C₃) : σ g v = v := by
      rw [apply_eq_pow, pow_apply_eq_iterate, Function.iterate_fixed hrv]
    let f : IntertwiningMap (trivial (ZMod 2) C₃ (ZMod 2)) σ :=
      ⟨LinearMap.toSpanSingleton (ZMod 2) V v, fun g ↦ by ext; simp [hgv]⟩
    have hf : f ≠ 0 := fun h ↦ hv (by simpa [f] using DFunLike.congr_fun h 1)
    exact Or.inl (nonempty_equiv_of_ne_zero f hf)
  · push Not at hfix
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hT : σ r (σ r v) = v + σ r v := by
      have hu := hfix (σ r (σ r v) + σ r v + v)
      rw [map_add, map_add, h3] at hu
      have h0 : σ r (σ r v) + σ r v + v = 0 := by
        by_contra hne
        exact hu hne (by abel)
      rw [add_assoc] at h0
      rw [eq_neg_of_add_eq_zero_left h0, ZModModule.neg_eq_self, add_comm]
    have := isIrreducible_mulAlphaRep
    let f : IntertwiningMap mulAlphaRep σ :=
      ⟨cyclicMap (σ r) v, fun g ↦ by
        rw [apply_eq_pow σ g, apply_eq_pow mulAlphaRep g, mulAlphaRep_r,
          Module.End.commute_pow_left_of_commute (comp_cyclicMap (σ r) v hT)]⟩
    have hf : f ≠ 0 := fun h ↦ hv (by
      simpa [f, cyclicMap_single_zero] using DFunLike.congr_fun h (Pi.single 0 1))
    exact Or.inr (nonempty_equiv_of_ne_zero f hf)

/-- The trivial module and `𝔽₄` are not isomorphic: they have dimensions `1` and `2`. -/
theorem not_nonempty_equiv_trivial_mulAlphaRep :
    ¬ Nonempty ((trivial (ZMod 2) C₃ (ZMod 2)).Equiv mulAlphaRep) := by
  rintro ⟨φ⟩
  have h := φ.toLinearEquiv.finrank_eq
  rw [finrank_self, finrank_fin_fun] at h
  exact absurd h (by decide)

/-- **`C₃` has three `2`-regular classes**: every element has order dividing `3`, and `C₃` is
commutative. Against the two simple `𝔽₂[C₃]`-modules, the count of simple modules by `p`-regular
classes needs the field to split the group. -/
theorem card_pRegularConjClasses_two : Nat.card (pRegularConjClasses 2 C₃) = 3 := by
  have h : pRegularConjClasses 2 C₃ = Set.univ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    simp only [Set.mem_univ, iff_true, mk_mem_pRegularConjClasses_iff]
    exact (coprime_two_orderOf g).symm
  rw [h, Nat.card_univ, ← Nat.card_congr ConjClasses.mkEquiv]
  simp

end TauCeti.Examples.BrauerCharacterNonSplit
