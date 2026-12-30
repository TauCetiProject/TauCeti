/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Towers of radical extensions of prime degree

Fix `m : ℕ`. An intermediate field `E` of `K / F` is the top of a radical tower of exponent `m` if
it is obtained from `F` by successively adjoining elements `d` with `d ^ ℓ` in the previous field,
for prime divisors `ℓ` of `m`. These are finite extensions of `F`, and the compositum of two of them
is another one. For `m = 2` they are the towers of square roots, which are studied further in
`TauCeti.FieldTheory.IntermediateField.SquareRootTower.Basic`.

If `F` contains the `ℓ`-th roots of unity for the primes `ℓ` dividing `m`, then every step of the
tower is trivial or a cyclic extension of prime degree `ℓ`. The union of all the towers in a
separable closure of `F` is a field in which every element is an `m`-th power, if `m ≠ 0` in `F`.
So a statement about fields with `m`-th roots, such as those on differential symbols in
characteristic `p` with `m = p - 1`, descends to `F` through cyclic extensions of prime degree.

## Main definitions

* `IntermediateField.IsRadicalTower m E`: the intermediate field `E` is the top of a radical tower
  of exponent `m`.

## Main results

* `IntermediateField.IsRadicalTower.sup`, `IntermediateField.IsRadicalTower.iSup`,
  `IntermediateField.IsRadicalTower.map`, `IntermediateField.IsRadicalTower.normalClosure`: finite
  composita, images and normal closures of radical towers are radical towers.
* `IntermediateField.isRadicalTower_map_iff`, `IntermediateField.isRadicalTower_top_iff`: being a
  radical tower does not depend on the ambient field.
* `IntermediateField.IsRadicalTower.exists_lift_eq`: a radical tower contained in an intermediate
  field `L` is a radical tower of `L`.
* `IntermediateField.mem_iSup_isRadicalTower_iff`: the compositum of all radical towers is their
  union.
* `IntermediateField.isGalois_and_finrank_eq_of_eq_sup`: the steps of a radical tower are trivial or
  Galois of prime degree, in the presence of roots of unity.
* `IntermediateField.exists_forall_mem_isRadicalTower_and_exists_pow_eq`: a separable extension
  with `m`-th roots that is the union of its radical towers.
-/

public section

open Module

namespace IntermediateField

variable {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K'] {m : ℕ}

/-- `E.IsRadicalTower m` means that `E` is obtained from `F` by finitely many steps `E' ⊆ E'(d)`
with `d ^ ℓ ∈ E'` for a prime divisor `ℓ` of `m`. A step with `d ∈ E'` is allowed and does not
change the field. -/
inductive IsRadicalTower (m : ℕ) : IntermediateField F K → Prop
  /-- The base field is a tower with no steps. -/
  | bot : IsRadicalTower m ⊥
  /-- Adjoining an `ℓ`-th root of an element of the field, for a prime `ℓ ∣ m`, extends a tower. -/
  | sup_adjoin {E : IntermediateField F K} (hE : IsRadicalTower m E) {ℓ : ℕ} (hℓ : ℓ.Prime)
      (hm : ℓ ∣ m) {d : K} (hd : d ^ ℓ ∈ E) : IsRadicalTower m (E ⊔ F⟮d⟯)

attribute [simp] IsRadicalTower.bot

namespace IsRadicalTower

variable {E E' : IntermediateField F K}

/-- Adjoining a square root of an element of the field extends a radical tower of exponent `2`. -/
theorem sup_adjoin_of_sq_mem (hE : E.IsRadicalTower 2) {d : K} (hd : d ^ 2 ∈ E) :
    (E ⊔ F⟮d⟯).IsRadicalTower 2 :=
  hE.sup_adjoin Nat.prime_two dvd_rfl hd

/-- The top of a radical tower is a finite extension. -/
theorem finiteDimensional (hE : E.IsRadicalTower m) : FiniteDimensional F E := by
  induction hE with
  | bot => infer_instance
  | @sup_adjoin E _ ℓ hℓ _ d hd ih =>
    have hE' : IsIntegral F (d ^ ℓ) := by
      simpa using (Algebra.IsIntegral.isIntegral (R := F) (⟨_, hd⟩ : E)).map E.val
    have := adjoin.finiteDimensional (hE'.of_pow hℓ.pos)
    infer_instance

/-- The elements of a radical tower are integral over the base field. -/
theorem isIntegral (hE : E.IsRadicalTower m) {x : K} (hx : x ∈ E) : IsIntegral F x :=
  have := hE.finiteDimensional
  isIntegral_iff.1 (IsIntegral.of_finite F (⟨x, hx⟩ : E))

/-- The compositum of two radical towers is a radical tower. -/
protected theorem sup (hE : E.IsRadicalTower m) (hE' : E'.IsRadicalTower m) :
    (E ⊔ E').IsRadicalTower m := by
  induction hE' with
  | bot => simpa using hE
  | sup_adjoin _ hℓ hm hd ih =>
    exact sup_assoc E _ _ ▸ ih.sup_adjoin hℓ hm (le_sup_right (a := E) hd)

/-- The compositum of finitely many radical towers is a radical tower. -/
protected theorem iSup {ι : Type*} [Finite ι] {E : ι → IntermediateField F K}
    (hE : ∀ i, (E i).IsRadicalTower m) : (⨆ i, E i).IsRadicalTower m := by
  have := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction .bot (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ hE i

/-- The image of a radical tower under an `F`-algebra homomorphism is a radical tower. -/
protected theorem map (hE : E.IsRadicalTower m) (f : K →ₐ[F] K') :
    (E.map f).IsRadicalTower m := by
  induction hE with
  | bot => rw [map_bot]; exact bot
  | @sup_adjoin E _ ℓ hℓ hm d hd ih =>
    rw [map_sup, adjoin_map, Set.image_singleton]
    exact ih.sup_adjoin hℓ hm (by rw [← map_pow]; exact (map_mem_map E f).2 hd)

/-- A radical tower of exponent `m` is contained in every intermediate field closed under `ℓ`-th
roots for the prime divisors `ℓ` of `m`. -/
theorem le (hE : E.IsRadicalTower m)
    (hE' : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∀ x : K, x ^ ℓ ∈ E' → x ∈ E') : E ≤ E' := by
  induction hE with
  | bot => exact bot_le
  | sup_adjoin _ hℓ hm hd ih =>
    exact sup_le ih (adjoin_simple_le_iff.2 (hE' _ hℓ hm _ (ih hd)))

/-- Finitely many elements that lie in radical towers lie in a common one. -/
theorem exists_forall_mem {s : List K} (hs : ∀ x ∈ s, ∃ E : IntermediateField F K,
    E.IsRadicalTower m ∧ x ∈ E) :
    ∃ E : IntermediateField F K, E.IsRadicalTower m ∧ ∀ x ∈ s, x ∈ E := by
  induction s with
  | nil => exact ⟨⊥, .bot, by simp⟩
  | cons a s ih =>
    obtain ⟨E, hE, h⟩ := ih fun x hx ↦ hs x (List.mem_cons_of_mem a hx)
    obtain ⟨E', hE', h'⟩ := hs a List.mem_cons_self
    refine ⟨E ⊔ E', hE.sup hE', fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_sup_right (a := E) h'
    · exact le_sup_left (b := E') (h x hx)

end IsRadicalTower

/-- An intermediate field is a radical tower exactly when its image under an `F`-algebra
homomorphism is one. -/
@[simp]
theorem isRadicalTower_map_iff {E : IntermediateField F K} {f : K →ₐ[F] K'} :
    (E.map f).IsRadicalTower m ↔ E.IsRadicalTower m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  generalize hG : E.map f = G at h
  induction h generalizing E with
  | bot =>
    rw [map_injective f (hG.trans (map_bot f).symm)]
    exact .bot
  | @sup_adjoin G _ ℓ hℓ hm x hx ih =>
    have hxE : x ∈ E.map f := by
      rw [hG]
      exact le_sup_right (a := G) (mem_adjoin_simple_self F x)
    obtain ⟨y, -, rfl⟩ := (mem_map E).1 hxE
    have hGf : (G.comap f).map f = G := map_comap_eq_self <| by
      rw [AlgHom.fieldRange_eq_map]
      exact (le_sup_left.trans hG.ge).trans (map_mono f le_top)
    have hE : E = G.comap f ⊔ F⟮y⟯ := map_injective f <| by
      rw [hG, map_sup, hGf, adjoin_map, Set.image_singleton]
    rw [hE]
    exact (ih hGf).sup_adjoin hℓ hm (mem_comap.2 (by rwa [map_pow]))

/-- **Being a radical tower is intrinsic**: an intermediate field `E` of `K / F` is a radical tower
in `K` exactly when `E / F` is a radical tower in `E` itself. -/
@[simp]
theorem isRadicalTower_top_iff {E : IntermediateField F K} :
    (⊤ : IntermediateField F E).IsRadicalTower m ↔ E.IsRadicalTower m := by
  rw [← isRadicalTower_map_iff (f := E.val), ← AlgHom.fieldRange_eq_map, fieldRange_val]

/-- A radical tower contained in an intermediate field `L` is a radical tower of `L`. -/
theorem IsRadicalTower.exists_lift_eq {E : IntermediateField F K} (hE : E.IsRadicalTower m)
    {L : IntermediateField F K} (hL : E ≤ L) :
    ∃ E' : IntermediateField F L, E'.IsRadicalTower m ∧ lift E' = E :=
  ⟨restrict hL, (isRadicalTower_map_iff (f := L.val)).1 (by rwa [← lift_restrict hL] at hE),
    lift_restrict hL⟩

/-- The normal closure of a radical tower in any extension `K'` of `F` is a radical tower. Here the
normal closure is the field generated by the images of all embeddings into `K'`. It need not be
normal over `F`, because `K'` need not contain all conjugates. -/
protected theorem IsRadicalTower.normalClosure {E : IntermediateField F K}
    (hE : E.IsRadicalTower m) :
    (IntermediateField.normalClosure F E K').IsRadicalTower m := by
  have := hE.finiteDimensional
  rw [normalClosure_def]
  refine .iSup fun f ↦ ?_
  rw [AlgHom.fieldRange_eq_map]
  exact (isRadicalTower_top_iff.2 hE).map f

/-- The compositum of all radical towers of exponent `m` is their union. -/
theorem mem_iSup_isRadicalTower_iff {x : K} :
    x ∈ ⨆ E : {E : IntermediateField F K // E.IsRadicalTower m}, (E : IntermediateField F K) ↔
      ∃ E : IntermediateField F K, E.IsRadicalTower m ∧ x ∈ E := by
  have : Nonempty {E : IntermediateField F K // E.IsRadicalTower m} := ⟨⟨⊥, .bot⟩⟩
  have hdir : Directed (· ≤ ·)
      (Subtype.val : {E : IntermediateField F K // E.IsRadicalTower m} → _) := fun E E' ↦
    ⟨⟨_, E.property.sup E'.property⟩, le_sup_left, le_sup_right⟩
  rw [mem_iSup_of_directed hdir]
  simp

/-- **The steps of a radical tower.** Let `ℓ` be a prime and suppose that `E` contains a
primitive `ℓ`-th root of unity. If `L = E ⊔ F(d)` with `d ^ ℓ ∈ E` and `d ∉ E`, then `L / E` is
Galois of degree `ℓ`. -/
theorem isGalois_and_finrank_eq_of_eq_sup {E L : IntermediateField F K} [Algebra E L]
    (hEL : ∀ x : E, (algebraMap E L x : K) = x) {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) {d : L} (hd : (d : K) ^ ℓ ∈ E) (hdE : (d : K) ∉ E)
    (hL : L = E ⊔ F⟮(d : K)⟯) : IsGalois E L ∧ finrank E L = ℓ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hd' : d ^ ℓ = algebraMap E L ⟨_, hd⟩ := Subtype.ext (hEL ⟨_, hd⟩).symm
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_eq_sup hEL d hL
  refine ⟨TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hd' htop, ?_⟩
  obtain ⟨-, -, hdvd, -⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hd' htop
  refine ((Nat.dvd_prime hℓ).1 hdvd).resolve_left fun h1 ↦ hdE ?_
  -- In degree one `d` would lie in `E`.
  obtain ⟨x, rfl⟩ := mem_bot.1 (bot_eq_top_iff_finrank_eq_one.2 h1 ▸ mem_top (x := d))
  exact hEL x ▸ x.property

variable (F) in
/-- **The union of the radical towers.** If `m ≠ 0` in `F`, then `F` has a separable algebraic
extension `K` that is the union of its radical towers of exponent `m`, and in which every element
is an `m`-th power. -/
theorem exists_forall_mem_isRadicalTower_and_exists_pow_eq (hm : (m : F) ≠ 0) :
    ∃ K : IntermediateField F (SeparableClosure F),
      (∀ x : K, ∃ E : IntermediateField F K, E.IsRadicalTower m ∧ x ∈ E) ∧
        ∀ c : K, ∃ d, d ^ m = c := by
  let M := SeparableClosure F
  let ι := {E : IntermediateField F M // E.IsRadicalTower m}
  refine ⟨⨆ E : ι, E.val, fun x ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨E, hE, hx⟩ := mem_iSup_isRadicalTower_iff.1 x.property
    obtain ⟨E', hE', h⟩ := hE.exists_lift_eq (le_iSup (Subtype.val : ι → _) ⟨E, hE⟩)
    exact ⟨E', hE', (mem_lift x).1 (h ▸ hx)⟩
  · -- Extract the roots of prime order one after the other.
    have key (n : ℕ) (hn : n ∣ m) (x : M) (hx : x ^ n ∈ ⨆ E : ι, E.val) :
        x ∈ ⨆ E : ι, E.val := by
      induction n using induction_on_primes generalizing x with
      | zero => simp [zero_dvd_iff.1 hn] at hm
      | one => simpa using hx
      | prime_mul ℓ n hℓ ih =>
        refine ih ((Dvd.intro_left ℓ rfl).trans hn) x ?_
        rw [mul_comm, pow_mul] at hx
        obtain ⟨E, hE, h⟩ := mem_iSup_isRadicalTower_iff.1 hx
        exact mem_iSup_isRadicalTower_iff.2 ⟨_,
          hE.sup_adjoin hℓ ((Dvd.intro n rfl).trans hn) h,
          le_sup_right (a := E) (mem_adjoin_simple_self F _)⟩
    have : NeZero (m : M) := ⟨by rwa [← map_natCast (algebraMap F M), Ne, map_eq_zero]⟩
    obtain ⟨d, hd⟩ := IsSepClosed.exists_pow_nat_eq (c : M) m
    exact ⟨⟨d, key m dvd_rfl d (hd ▸ c.property)⟩, Subtype.ext hd⟩

end IntermediateField
