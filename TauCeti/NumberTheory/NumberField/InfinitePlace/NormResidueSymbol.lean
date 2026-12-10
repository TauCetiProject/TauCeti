/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Norm-residue symbols at the infinite places of a field

Let `K` be a field containing the `n`-th roots of unity and `v` an infinite place of `K`, with
completion `K_v`, which is `ℝ` or `ℂ`. For `a, b ∈ Kˣ` the **degree-`n` norm-residue symbol at
`v`** is the root of unity

```text
(a, b)_v = Art_v(a)(β) / β ∈ μ_n(K),        βⁿ = b,
```

where `Art_v = TauCeti.ClassFieldTheory.infiniteArtinAt v` is the archimedean Artin map of `K_v`
and `β` is an `n`-th root of the image of `b` in an algebraic closure of `K_v`. As for the
finite-place symbol `IsDedekindDomain.HeightOneSpectrum.normResidueSymbolAtFinitePlace`, the first
argument enters the Artin map, the second supplies the radical, and the value is read in
`rootsOfUnity n K`, so that the symbols at all places of a number field lie in one group.

The absolute Galois group of `K_v` has order at most two, so `Art_v(a)` has a unique
representative and the value does not depend on the radical `β`
(`NumberField.InfinitePlace.normResidueSymbol_spec`). In a finite normal extension `L/K` the
symbol is the action of the local Artin symbol
`TauCeti.ClassFieldTheory.infiniteLocalArtinAt K L v` on any `n`-th root of `b` in `L`
(`NumberField.InfinitePlace.normResidueSymbol_spec_of_infiniteLocalArtinAt`); this is the form in
which the archimedean factors enter Hilbert's product formula.

The values are explicit. The symbol is trivial at a complex place, hence at every infinite place
when `n > 2`, since then no infinite place is real. At a real place it is trivial as soon as `a`
or `b` is positive there, while `(a, b)_v = -1` when both are negative and `n = 2`.

## Main definitions

* `NumberField.InfinitePlace.normResidueSymbol v n a b`: the degree-`n` norm-residue symbol at the
  infinite place `v`, with values in `rootsOfUnity n K`.

## Main results

* `NumberField.InfinitePlace.normResidueSymbol_spec`: every representative of `Art_v(a)` moves every
  `n`-th root of `b` by the symbol.
* `NumberField.InfinitePlace.normResidueSymbol_spec_of_infiniteLocalArtinAt`: the same
  characterization through the local Artin symbol in a finite normal extension.
* `NumberField.InfinitePlace.normResidueSymbol_mul_left`,
  `NumberField.InfinitePlace.normResidueSymbol_mul_right`: bimultiplicativity.
* `NumberField.InfinitePlace.normResidueSymbol_eq_one_of_infiniteArtinAt_eq_one`: the symbol is
  trivial when the Artin symbol of its first argument is.
* `NumberField.InfinitePlace.normResidueSymbol_eq_one_of_isComplex`,
  `NumberField.InfinitePlace.normResidueSymbol_eq_one_of_two_lt`: triviality at complex places,
  and at every infinite place when `n > 2`.
* `NumberField.InfinitePlace.normResidueSymbol_eq_one_of_pos_left`,
  `NumberField.InfinitePlace.normResidueSymbol_eq_one_of_pos_right`,
  `NumberField.InfinitePlace.coe_normResidueSymbol_two_eq_neg_one`,
  `NumberField.InfinitePlace.coe_normResidueSymbol_two_eq_neg_one_iff`: the values at a real place.

## References

* J. S. Milne, *Class Field Theory*, Chapter VIII, §5, the paragraph after Theorem 5.11, p. 248,
  for the archimedean values of the Hilbert symbol.
* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, Chapter IV, §5, (5.1),
  p. 143, for the orientation of the symbol.
-/

public section

noncomputable section

open TauCeti TauCeti.ClassFieldTheory

namespace NumberField.InfinitePlace

variable {K : Type} [Field K] (v : InfinitePlace K)

variable {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The `n`-th roots of unity of `K` are those of the algebraic closure of `K_v`. -/
private def rootsEquiv : rootsOfUnity n K ≃* rootsOfUnity n (AlgebraicClosure v.Completion) :=
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap K (AlgebraicClosure v.Completion)).injective
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)

/-- A representative of the archimedean Artin symbol, used only to construct the symbol. -/
private def artinRep (a : Kˣ) : Gal(AlgebraicClosure v.Completion/v.Completion) :=
  (QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
    (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))).choose

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
private theorem mk_artinRep (a : Kˣ) :
    (v.artinRep a : TopologicalAbelianization Gal(AlgebraicClosure v.Completion/v.Completion)) =
      infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a) :=
  (QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
    (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))).choose_spec

variable (n) in
/-- An auxiliary radical used only to construct the symbol. -/
private def radical (b : Kˣ) : AlgebraicClosure v.Completion :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure v.Completion) (b : K))
    (NeZero.pos n)).choose

omit [HasEnoughRootsOfUnity K n] in
private theorem radical_pow (b : Kˣ) :
    radical v n b ^ n = algebraMap K (AlgebraicClosure v.Completion) (b : K) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure v.Completion) (b : K))
    (NeZero.pos n)).choose_spec

omit [HasEnoughRootsOfUnity K n] in
/-- A `K_v`-automorphism of the algebraic closure moves an `n`-th root of an element of `K` by an
`n`-th root of unity. -/
private theorem apply_div_self_pow_eq_one (σ : Gal(AlgebraicClosure v.Completion/v.Completion))
    {β : AlgebraicClosure v.Completion}
    (hβ : β ^ n = algebraMap K (AlgebraicClosure v.Completion) (b : K)) (hb : (b : K) ≠ 0) :
    (σ β / β) ^ n = 1 := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at hβ
    exact hb hβ
  rw [div_pow, ← map_pow, hβ,
    IsScalarTower.algebraMap_apply K v.Completion (AlgebraicClosure v.Completion),
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply, ← hβ, div_self (pow_ne_zero n hβ0)]

variable (n) in
/-- The **degree-`n` norm-residue symbol at the infinite place `v`**, with values in the roots of
unity of `K`: the root of unity by which the archimedean Artin symbol of `a` moves an `n`-th root
of `b`. The first argument enters the Artin map, as for
`IsDedekindDomain.HeightOneSpectrum.normResidueSymbolAtFinitePlace`. -/
def normResidueSymbol (a b : Kˣ) : rootsOfUnity n K :=
  (rootsEquiv v).symm (rootsOfUnity.mkOfPowEq
    (v.artinRep a (radical v n b) / radical v n b)
    (apply_div_self_pow_eq_one v _ (radical_pow v b) b.ne_zero))

/-- The norm-residue symbol at `v`, read in the algebraic closure of `K_v`, is `σ β / β` for the
representative `σ` of the Artin symbol of `a` and every `n`-th root `β` of `b`. -/
theorem algebraMap_normResidueSymbol (a b : Kˣ)
    (σ : Gal(AlgebraicClosure v.Completion/v.Completion))
    (hσ : (σ : TopologicalAbelianization Gal(AlgebraicClosure v.Completion/v.Completion)) =
      infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
    {β : AlgebraicClosure v.Completion}
    (hβ : β ^ n = algebraMap K (AlgebraicClosure v.Completion) (b : K)) :
    algebraMap K (AlgebraicClosure v.Completion) ((v.normResidueSymbol n a b : Kˣ) : K) =
      σ β / β := by
  -- `G_{K_v}` has order at most two, so `Art_v(a)` has only one representative.
  have hout : v.artinRep a = σ := by
    rw [← inv_mul_eq_one]
    exact eq_one_of_mk_eq_one v ((QuotientGroup.eq_one_iff _).mpr
      (QuotientGroup.eq.mp ((v.mk_artinRep a).trans hσ.symm)))
  simp only [normResidueSymbol, rootsEquiv, rootsOfUnityEquivOfPrimitiveRoots_symm_apply,
    rootsOfUnity.coe_mkOfPowEq, hout]
  exact (σ.restrictScalars K).apply_div_self_eq_of_pow_eq ((radical_pow v b).trans hβ.symm)

/-- **The Artin characterization of the norm-residue symbol at an infinite place.** The
representative of `Art_v(a)` moves every `n`-th root of `b` by the root of unity `(a, b)_v`. -/
theorem normResidueSymbol_spec (a b : Kˣ) (σ : Gal(AlgebraicClosure v.Completion/v.Completion))
    (hσ : (σ : TopologicalAbelianization Gal(AlgebraicClosure v.Completion/v.Completion)) =
      infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
    {β : AlgebraicClosure v.Completion}
    (hβ : β ^ n = algebraMap K (AlgebraicClosure v.Completion) (b : K)) :
    σ β = algebraMap K (AlgebraicClosure v.Completion) ((v.normResidueSymbol n a b : Kˣ) : K) *
      β := by
  rw [v.algebraMap_normResidueSymbol a b σ hσ hβ,
    div_mul_cancel₀ _ (ne_zero_of_pow_eq_algebraMap hβ)]

/-- **The Artin characterization in a finite normal extension.** An automorphism representing the
local Artin symbol of `a` at `v` acts on every `n`-th root of `b` in a finite normal extension `L`
of `K` by multiplication by `(a, b)_v`. -/
theorem normResidueSymbol_spec_of_infiniteLocalArtinAt {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Normal K L] (a b : Kˣ) (σ : Gal(L/K))
    (hσ : Group.Abelianization.of σ =
      infiniteLocalArtinAt K L v (Units.map (algebraMap K v.Completion).toMonoidHom a))
    {β : L} (hβ : β ^ n = algebraMap K L (b : K)) :
    σ β = algebraMap K L ((v.normResidueSymbol n a b : Kˣ) : K) * β := by
  let j : L →ₐ[K] AlgebraicClosure v.Completion := IsAlgClosed.lift
  obtain ⟨τ, hτ⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
  let σ' := j.restrictNormalHom (AlgEquiv.restrictScalarsHom K τ)
  have hab : Group.Abelianization.of σ = Group.Abelianization.of σ' := by
    rw [hσ, infiniteLocalArtinAt_eq_of_mk_eq_infiniteArtinAt v τ hτ j σ'
      (fun y ↦ j.restrictNormalHom_commutes (AlgEquiv.restrictScalarsHom K τ) y)]
  -- The action on the radical factors through the abelianization via its Kummer character.
  have hβ₀ := ne_zero_of_pow_eq_algebraMap hβ
  let χ : Gal(L/K) →* Lˣ :=
    MonoidHom.mk' (fun g ↦ Units.mk0 (g β / β) (div_ne_zero (by simpa using hβ₀) hβ₀))
      (fun g h ↦ Units.ext (g.mul_apply_div_self_of_pow_eq h hβ))
  have hχ : χ σ = χ σ' := congrArg (Group.Abelianization.lift χ) hab
  have hact : σ β = σ' β := (div_left_inj₀ hβ₀).mp (congrArg Units.val hχ)
  have hjβ : j β ^ n = algebraMap K (AlgebraicClosure v.Completion) (b : K) := by
    rw [← map_pow, hβ, AlgHom.commutes]
  have key : j (σ β) = j (algebraMap K L ((v.normResidueSymbol n a b : Kˣ) : K) * β) := by
    rw [hact, j.restrictNormalHom_commutes, map_mul, AlgHom.commutes]
    exact v.normResidueSymbol_spec a b τ hτ hjβ
  exact j.injective key

/-- The norm-residue symbol at `v` is multiplicative in the Artin argument. -/
theorem normResidueSymbol_mul_left (a a' b : Kˣ) :
    v.normResidueSymbol n (a * a') b = v.normResidueSymbol n a b * v.normResidueSymbol n a' b := by
  obtain ⟨σ, hσ⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
  obtain ⟨σ', hσ'⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a'))
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure v.Completion)).injective
  -- `Field.absoluteGaloisGroupAbelianization K_v` is by definition the quotient of
  -- `Gal(AlgebraicClosure K_v/K_v)` used here, so the two multiplications on it agree by `rfl`.
  have hσσ' : ((σ * σ' : Gal(AlgebraicClosure v.Completion/v.Completion)) :
      TopologicalAbelianization Gal(AlgebraicClosure v.Completion/v.Completion)) =
        infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom (a * a')) := by
    rw [map_mul, map_mul, ← hσ, ← hσ', QuotientGroup.mk_mul]
    rfl
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  rw [v.algebraMap_normResidueSymbol (a * a') b (σ * σ') hσσ' (radical_pow v b),
    v.algebraMap_normResidueSymbol a b σ hσ (radical_pow v b),
    v.algebraMap_normResidueSymbol a' b σ' hσ' (radical_pow v b)]
  exact (σ.restrictScalars K).mul_apply_div_self_of_pow_eq (σ'.restrictScalars K)
    (radical_pow v b)

/-- The norm-residue symbol at `v` is multiplicative in the radical argument. -/
theorem normResidueSymbol_mul_right (a b b' : Kˣ) :
    v.normResidueSymbol n a (b * b') = v.normResidueSymbol n a b * v.normResidueSymbol n a b' := by
  obtain ⟨σ, hσ⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure v.Completion)).injective
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  rw [v.algebraMap_normResidueSymbol a (b * b') σ hσ (β := radical v n b * radical v n b')
      (by rw [mul_pow, radical_pow, radical_pow, Units.val_mul, map_mul]),
    v.algebraMap_normResidueSymbol a b σ hσ (radical_pow v b),
    v.algebraMap_normResidueSymbol a b' σ hσ (radical_pow v b'), map_mul, mul_div_mul_comm]

/-- The norm-residue symbol at `v` is trivial when the Artin argument is `1`. -/
@[simp]
theorem normResidueSymbol_one_left (b : Kˣ) : v.normResidueSymbol n 1 b = 1 := by
  simpa using v.normResidueSymbol_mul_left (n := n) 1 1 b

/-- The norm-residue symbol at `v` is trivial when the radical argument is `1`. -/
@[simp]
theorem normResidueSymbol_one_right (a : Kˣ) : v.normResidueSymbol n a 1 = 1 := by
  simpa using v.normResidueSymbol_mul_right (n := n) a 1 1

/-- The norm-residue symbol at `v` is trivial when the archimedean Artin symbol of its first
argument is trivial. -/
theorem normResidueSymbol_eq_one_of_infiniteArtinAt_eq_one {a : Kˣ}
    (ha : infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a) = 1) (b : Kˣ) :
    v.normResidueSymbol n a b = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure v.Completion)).injective
  -- As in `normResidueSymbol_mul_left`, the two identities of `G_{K_v}^ab` agree by `rfl`.
  rw [v.algebraMap_normResidueSymbol a b 1 (by rw [ha, QuotientGroup.mk_one]; rfl)
      (radical_pow v b),
    AlgEquiv.one_apply, div_self (ne_zero_of_pow_eq_algebraMap (radical_pow v b))]
  rw [OneMemClass.coe_one, Units.val_one, map_one]

/-- **The norm-residue symbol is trivial at a complex place**: the absolute Galois group of
`K_v ≅ ℂ` is trivial. -/
theorem normResidueSymbol_eq_one_of_isComplex (hv : v.IsComplex) (a b : Kˣ) :
    v.normResidueSymbol n a b = 1 :=
  v.normResidueSymbol_eq_one_of_infiniteArtinAt_eq_one
    (infiniteArtinAt_eq_one_of_isComplex v hv _) b

/-- **The norm-residue symbol is trivial at every infinite place when `n > 2`**: every infinite
place is then complex, since a real place would carry a primitive `n`-th root of unity to `±1`. -/
theorem normResidueSymbol_eq_one_of_two_lt (hn : 2 < n) (a b : Kˣ) :
    v.normResidueSymbol n a b = 1 := by
  refine v.normResidueSymbol_eq_one_of_isComplex (not_isReal_iff_isComplex.mp fun hv ↦ ?_) a b
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζ' := hζ.map_of_injective (embedding_of_isReal hv).injective
  have hsq : embedding_of_isReal hv ζ ^ 2 = 1 := by
    rcases pow_eq_one_iff_cases.mp hζ'.pow_eq_one with h | h | ⟨h, -⟩
    · omega
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  exact absurd (Nat.le_of_dvd two_pos (hζ'.dvd_of_pow_eq_one 2 hsq)) (by omega)

section Real

variable {v} (hv : v.IsReal)
include hv

/-- At a real place the symbol is trivial when the Artin argument is positive there. -/
theorem normResidueSymbol_eq_one_of_pos_left {a : Kˣ} (ha : 0 < embedding_of_isReal hv (a : K))
    (b : Kˣ) : v.normResidueSymbol n a b = 1 :=
  v.normResidueSymbol_eq_one_of_infiniteArtinAt_eq_one
    ((infiniteArtinAt_eq_one_iff_of_isReal v hv _).mpr
      (by rwa [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        Completion.extensionEmbeddingOfIsReal_algebraMap]))
    b

/-- At a real place the symbol is trivial when the radical argument is positive there: it then
has an `n`-th root in `K_v ≅ ℝ`, which every automorphism fixes. -/
theorem normResidueSymbol_eq_one_of_pos_right (a : Kˣ) {b : Kˣ}
    (hb : 0 < embedding_of_isReal hv (b : K)) : v.normResidueSymbol n a b = 1 := by
  obtain ⟨σ, hσ⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
  obtain ⟨r, hr⟩ := Completion.surjective_extensionEmbeddingOfIsReal hv
    ((embedding_of_isReal hv (b : K)) ^ (n⁻¹ : ℝ))
  have hrn : r ^ n = algebraMap K v.Completion (b : K) := by
    apply (Completion.extensionEmbeddingOfIsReal hv).injective
    rw [map_pow, hr, Completion.extensionEmbeddingOfIsReal_algebraMap,
      ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n), Real.rpow_one]
  have hβ : algebraMap v.Completion (AlgebraicClosure v.Completion) r ^ n =
      algebraMap K (AlgebraicClosure v.Completion) (b : K) := by
    rw [← map_pow, hrn, ← IsScalarTower.algebraMap_apply]
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure v.Completion)).injective
  rw [v.algebraMap_normResidueSymbol a b σ hσ hβ, AlgEquiv.commutes,
    div_self (ne_zero_of_pow_eq_algebraMap hβ)]
  rw [OneMemClass.coe_one, Units.val_one, map_one]

/-- **The real symbol of two negative elements.** At a real place, if `a` and `b` are both
negative there, then `(a, b)_v = -1` for `n = 2`: the Artin symbol of `a` is complex
conjugation, which negates the imaginary square root of `b`. -/
theorem coe_normResidueSymbol_two_eq_neg_one [HasEnoughRootsOfUnity K 2] {a b : Kˣ}
    (ha : embedding_of_isReal hv (a : K) < 0) (hb : embedding_of_isReal hv (b : K) < 0) :
    ((v.normResidueSymbol 2 a b : Kˣ) : K) = -1 := by
  have hext (x : Kˣ) : Completion.extensionEmbeddingOfIsReal hv
      ((Units.map (algebraMap K v.Completion).toMonoidHom x : v.Completionˣ) : v.Completion) =
        embedding_of_isReal hv (x : K) := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Completion.extensionEmbeddingOfIsReal_algebraMap]
  obtain ⟨σ, hσ⟩ :=
    QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure v.Completion/v.Completion))
      (infiniteArtinAt v (Units.map (algebraMap K v.Completion).toMonoidHom a))
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    -- The class of `1` is the identity of `G_{K_v}^ab` by `rfl`, as in
    -- `normResidueSymbol_mul_left`.
    have h1 := (infiniteArtinAt_eq_one_iff_of_isReal v hv _).mp (hσ.symm.trans rfl)
    rw [hext] at h1
    exact h1.not_gt ha
  set β := radical v 2 b
  have hβ := radical_pow v (n := 2) b
  have hβ0 : β ≠ 0 := ne_zero_of_pow_eq_algebraMap hβ
  -- `σ β` is a square root of `b`, so it is `β` or `-β`; it is not `β`, since `b` is not a square
  -- in `K_v ≅ ℝ`.
  have hσβ : σ β = -β := by
    have hsq : σ β ^ 2 = β ^ 2 := by
      rw [← map_pow, hβ, IsScalarTower.algebraMap_apply K v.Completion,
        AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun hfix ↦ ?_
    obtain ⟨r, hr⟩ := mem_range_algebraMap_of_fieldAbsoluteGaloisGroup_apply_eq v hσ1 hfix
    have hr2 : r ^ 2 = algebraMap K v.Completion (b : K) := by
      apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
      rw [map_pow, hr, hβ, ← IsScalarTower.algebraMap_apply]
    have h := congrArg (Completion.extensionEmbeddingOfIsReal hv) hr2
    rw [map_pow, Completion.extensionEmbeddingOfIsReal_algebraMap] at h
    exact (sq_nonneg _).not_gt (h ▸ hb)
  apply (algebraMap K (AlgebraicClosure v.Completion)).injective
  rw [v.algebraMap_normResidueSymbol a b σ hσ hβ, hσβ, neg_div, div_self hβ0, map_neg, map_one]

/-- **The quadratic symbol at a real place.** For `n = 2`, `(a, b)_v = -1` exactly when `a` and
`b` are both negative at `v`. -/
theorem coe_normResidueSymbol_two_eq_neg_one_iff [HasEnoughRootsOfUnity K 2] (a b : Kˣ) :
    ((v.normResidueSymbol 2 a b : Kˣ) : K) = -1 ↔
      embedding_of_isReal hv (a : K) < 0 ∧ embedding_of_isReal hv (b : K) < 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ coe_normResidueSymbol_two_eq_neg_one hv h.1 h.2⟩
  have hK : (-1 : K) ≠ 1 := by
    have : CharZero K := (embedding_of_isReal hv).charZero
    norm_num
  have hpos {x : Kˣ} (hx : ¬embedding_of_isReal hv (x : K) < 0) :
      0 < embedding_of_isReal hv (x : K) :=
    lt_of_le_of_ne (not_lt.mp hx) ((map_ne_zero _).mpr x.ne_zero).symm
  by_contra hab
  rw [not_and_or] at hab
  rcases hab with ha | hb
  · rw [normResidueSymbol_eq_one_of_pos_left hv (hpos ha) b] at h
    exact hK (by simpa using h.symm)
  · rw [normResidueSymbol_eq_one_of_pos_right hv a (hpos hb)] at h
    exact hK (by simpa using h.symm)

end Real

end NumberField.InfinitePlace
