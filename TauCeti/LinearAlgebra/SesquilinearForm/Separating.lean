/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Forms definite off the origin separate vectors

A semilinear map of two arguments `B` that is definite off the origin, `B x x ≠ 0` for `x ≠ 0`,
**separates** vectors: two vectors pairing identically against every vector are equal, because
their difference pairs to zero with itself. On a finite-dimensional space, a separating form
represents every pairing by a linear map, and a form definite off the origin identifies the space
semilinearly with its dual. In any dimension, the pairings of a vector with any finite linearly
independent family can be prescribed independently through a separating bilinear pairing. The
nonvanishing results only need additive commutative monoids and commuting scalar actions on the
target.

## Main results

* `LinearMap.SeparatingLeft.exists_apply_ne_zero` and
  `LinearMap.SeparatingLeft.exists_apply_ne_zero_and_apply_ne_zero`: through a left-separating
  sesquilinear map, a nonzero vector pairs nontrivially with some vector, and two nonzero vectors
  pair nontrivially with a common vector.
* `LinearMap.SeparatingRight.subsingleton_iff_of_injective`: for a right-separating sesquilinear
  map that is injective in its first variable, one side is trivial exactly when the other is.
* `LinearMap.SeparatingLeft.injective_of_pairing` and
  `LinearMap.SeparatingRight.injective_of_pairing`: one half of a pairing-preserving pair of maps is
  injective if the source pairing is separating on that side.
* `LinearMap.eq_of_forall_sesq_eq`: a form definite off the origin separates vectors.
* `LinearMap.exists_linearMap_forall_apply_eq_apply`: every pairing factors through a separating
  form on a finite-dimensional space.
* `LinearMap.SeparatingRight.surjective`: through a form separating the vectors of a
  finite-dimensional space, every linear functional on it is a pairing.
* `LinearMap.bijective_of_apply_self_ne_zero`: on a finite-dimensional space, a form definite off
  the origin is a bijection onto the dual.
* `LinearMap.SeparatingLeft.exists_forall_apply_eq`: a left-separating bilinear pairing over a
  field realizes prescribed values on any finite linearly independent family.
* `LinearMap.SeparatingLeft.exists_apply_eq_and_apply_eq`: prescribe the two values on an
  independent pair and obtain the two equations directly.
* `LinearMap.SeparatingLeft.exists_apply_eq_zero_and_apply_ne_zero_and_apply_ne_zero`: through a
  left-separating form, some vector pairs to zero with `u` and nontrivially with two given vectors
  that are not multiples of `u`.
* `LinearMap.SeparatingRight.exists_linearMap_apply_eq`: through a right-separating bilinear map,
  the linear functionals on a finite-dimensional right space are pairings with vectors depending
  linearly on the functional.
* `LinearMap.pairing_sub_apply_eq_zero`: the range of `1 - A` annihilates the fixed points of
  an adjoint map `B`.
* `LinearMap.SeparatingRight.injective_of_surjective_of_adjoint`: surjectivity of one map
  implies injectivity of its adjoint for a right-separating pairing.
* `LinearMap.SeparatingLeft.eq_zero_of_forall_addChar_apply_eq_one`: through a left-separating
  form over a field and a nontrivial additive character `ψ`, the characters `u ↦ ψ (B u w)`
  separate the vectors of `V`.
* `LinearMap.eq_sum_dualBasis`: for an involution `σ` and a form separating in its first
  variable, every vector expands in a dual basis of a finite basis.
* `LinearMap.linearIndependent_of_apply_eq_ite`: a dual family `e` of a family `b` for a form,
  `B (e i) (b j) = δᵢⱼ`, is linearly independent.
* `LinearMap.separatingLeft_of_isUnit_toMatrix₂`: for an injective `σ`, a form semilinear for `σ`
  in its first variable with an invertible Gram matrix is left-separating.
-/

public section

namespace LinearMap

section Separating

variable {S₁ S₂ R₁ R₂ M M₁ M₂ : Type*} [Semiring S₁] [Semiring S₂] [Semiring R₁] [Semiring R₂]
  [AddCommMonoid M] [Module S₁ M] [Module S₂ M] [SMulCommClass S₂ S₁ M]
  [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  {I₁ : R₁ →+* S₁} {I₂ : R₂ →+* S₂} {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M}

/-- For a left-separating sesquilinear map, a nonzero vector pairs nontrivially with some vector. -/
theorem SeparatingLeft.exists_apply_ne_zero (hB : B.SeparatingLeft) {x : M₁} (hx : x ≠ 0) :
    ∃ y : M₂, B x y ≠ 0 := by
  by_contra! h
  exact hx (hB x h)

/-- For a left-separating sesquilinear map, two nonzero vectors pair nontrivially with a common
vector. -/
theorem SeparatingLeft.exists_apply_ne_zero_and_apply_ne_zero (hB : B.SeparatingLeft)
    {x y : M₁} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ w : M₂, B x w ≠ 0 ∧ B y w ≠ 0 := by
  obtain ⟨u, hu⟩ := hB.exists_apply_ne_zero hx
  obtain ⟨v, hv⟩ := hB.exists_apply_ne_zero hy
  by_cases hyu : B y u = 0
  · by_cases hxv : B x v = 0
    · exact ⟨u + v, by simpa [hxv] using hu, by simpa [hyu] using hv⟩
    · exact ⟨v, hxv, hv⟩
  · exact ⟨u, hu, hyu⟩

/-- For a right-separating sesquilinear map that is injective in its first variable, the left space
is trivial exactly when the right space is. -/
theorem SeparatingRight.subsingleton_iff_of_injective (hB : B.SeparatingRight)
    (hB' : Function.Injective B) : Subsingleton M₁ ↔ Subsingleton M₂ := by
  refine ⟨fun _ ↦ subsingleton_of_forall_eq 0 fun y ↦ hB y fun x ↦ ?_, fun _ ↦ hB'.subsingleton⟩
  rw [Subsingleton.elim x 0, map_zero₂]

end Separating

section PairingMaps

variable {S₁ S₂ R₁ R₂ M M₁ M₂ N₁ N₂ : Type*} [Semiring S₁] [Semiring S₂] [Semiring R₁]
  [Semiring R₂] [AddCommMonoid M] [Module S₁ M] [Module S₂ M] [SMulCommClass S₂ S₁ M]
  [AddCommMonoid N₁] [Module R₁ N₁] [AddCommMonoid N₂] [Module R₂ N₂]
  {I₁ : R₁ →+* S₁} {I₂ : R₂ →+* S₂} {C : N₁ →ₛₗ[I₁] N₂ →ₛₗ[I₂] M}

/-- If a pair of maps preserves a pairing and the source pairing is left-separating, then the left
map is injective. The right map need not be linear. -/
theorem SeparatingLeft.injective_of_pairing [AddCommGroup M₁] [Module R₁ M₁] [AddCommMonoid M₂]
    [Module R₂ M₂] {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M} (hB : B.SeparatingLeft) {f : M₁ →ₗ[R₁] N₁}
    {g : M₂ → N₂} (hpair : ∀ x y, C (f x) (g y) = B x y) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun x hx ↦ hB x fun y ↦ by rw [← hpair, hx, map_zero₂]

/-- If a pair of maps preserves a pairing and the source pairing is right-separating, then the
right map is injective. The left map need not be linear. -/
theorem SeparatingRight.injective_of_pairing [AddCommMonoid M₁] [Module R₁ M₁] [AddCommGroup M₂]
    [Module R₂ M₂] {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M} (hB : B.SeparatingRight) {f : M₁ → N₁}
    {g : M₂ →ₗ[R₂] N₂} (hpair : ∀ x y, C (f x) (g y) = B x y) : Function.Injective g :=
  (injective_iff_map_eq_zero g).2 fun y hy ↦ hB y fun x ↦ by rw [← hpair, hy, map_zero]

end PairingMaps

variable {R S M P : Type*} [Semiring R] [CommSemiring S] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module S P] {I₁ I₂ : R →+* S}

/-- **A form definite off the origin separates vectors**: two vectors pairing identically against
every vector are equal, because their difference pairs to zero with itself.  Mathlib's
`LinearMap.SeparatingLeft` is the same separation stated as a property of the form; definiteness
off the origin is what supplies it here, and is the shape the callers carry it in. -/
theorem eq_of_forall_sesq_eq {B : M →ₛₗ[I₁] M →ₛₗ[I₂] P} (hdef : ∀ x : M, x ≠ 0 → B x x ≠ 0)
    {u v : M} (h : ∀ y : M, B u y = B v y) : u = v :=
  sub_eq_zero.1 <| not_not.1 fun hne ↦ hdef _ hne <| by simp [h]

/-- **Representing a pairing through a separating form.** Let `B` be a form on a finite-dimensional
space `V`, semilinear in the first variable and separating in the second, for instance a
nondegenerate sesquilinear form. Every pairing `S` of `V` with `W` of the same type has the form
`S x y = B x (T y)` for a linear map `T : W → V`. -/
theorem exists_linearMap_forall_apply_eq_apply {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] {I : K →+* K}
    {B : V →ₛₗ[I] V →ₗ[K] K} (hB : B.SeparatingRight) (S : V →ₛₗ[I] W →ₗ[K] K) :
    ∃ T : W →ₗ[K] V, ∀ x y, S x y = B x (T y) := by
  let b := Module.finBasis K V
  -- The pairings of `v` with a basis determine `v`, so by dimension they take all values.
  let Φ : V →ₗ[K] Fin (Module.finrank K V) → K := LinearMap.pi fun i ↦ B (b i)
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun v hv ↦ by
    have h : B.flip v = 0 := b.ext fun i ↦ congrFun hv i
    exact hB v fun x ↦ LinearMap.congr_fun h x
  let e := Φ.linearEquivOfInjective hΦ (by simp)
  refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ S (b i), fun x y ↦ ?_⟩
  have h : S.flip y = B.flip (e.symm (fun i ↦ S (b i) y)) := b.ext fun i ↦
    (congrFun (e.apply_symm_apply fun i ↦ S (b i) y) i).symm
  exact LinearMap.congr_fun h x

/-- **Riesz representation for a right-separating form.** If a form `B`, semilinear in the first
variable for a surjective `I`, separates the vectors of a finite-dimensional space `W`, then every
linear functional on `W` is `B u` for some `u`. -/
theorem SeparatingRight.surjective {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {I : K →+* K} [RingHomSurjective I]
    {B : V →ₛₗ[I] W →ₗ[K] K} (hB : B.SeparatingRight) : Function.Surjective B := by
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
  have hW := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range B)
  have hbot : (LinearMap.range B).dualCoannihilator = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun u hu ↦
      hB u fun v ↦ (Submodule.mem_dualCoannihilator u).1 hu _ ⟨v, rfl⟩
  rw [hbot, finrank_bot, add_zero] at hW
  rw [hW, Subspace.dual_finrank_eq]

/-- **Riesz representation for a form definite off the origin.** On a finite-dimensional space
`V`, a form `B`, semilinear in the first variable for a surjective `I` and with `B x x ≠ 0` for
`x ≠ 0`, identifies `V` semilinearly with its dual: every linear functional is `B u` for a unique
`u`. -/
theorem bijective_of_apply_self_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {I : K →+* K} [RingHomSurjective I] {B : V →ₛₗ[I] V →ₗ[K] K}
    (hdef : ∀ x : V, x ≠ 0 → B x x ≠ 0) : Function.Bijective B := by
  have hdef' (u : V) (hu : B u u = 0) : u = 0 := not_not.1 fun hne ↦ hdef u hne hu
  exact ⟨(injective_iff_map_eq_zero B).2 fun u hu ↦ hdef' u (congrArg (· u) hu),
    SeparatingRight.surjective fun u hu ↦ hdef' u (hu u)⟩

/-- **Prescribing finitely many pairings through a left-separating pairing.** Over a field, let `B`
pair `V` with `W` and separate the vectors of `V`. For any finite linearly independent family `v`
in `V` and any scalars `c`, there is `w ∈ W` with `B (v i) w = c i` for all `i`. No
finite-dimensionality of `V` or `W` is needed. -/
theorem SeparatingLeft.exists_forall_apply_eq {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.SeparatingLeft) {ι : Type*} [Finite ι]
    {v : ι → V} (hv : LinearIndependent K v) (c : ι → K) :
    ∃ w : W, ∀ i, B (v i) w = c i := by
  obtain ⟨w, hw⟩ := (hv.map' B (separatingLeft_iff_ker_eq_bot.mp hB)).pi_surjective c
  exact ⟨w, fun i ↦ by simpa only [LinearMap.pi_apply, Function.comp_apply] using congrFun hw i⟩

/-- A left-separating bilinear pairing realizes any two prescribed values on an independent
pair. Neither space needs to be finite-dimensional. -/
theorem SeparatingLeft.exists_apply_eq_and_apply_eq {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.SeparatingLeft) {u v : V}
    (hli : LinearIndependent K ![u, v]) (a b : K) : ∃ w, B u w = a ∧ B v w = b := by
  obtain ⟨w, hw⟩ := hB.exists_forall_apply_eq hli ![a, b]
  exact ⟨w, by simpa [Fin.forall_fin_succ] using hw⟩

/-- **A vector orthogonal to `u` and to neither of two vectors off the line of `u`.** Over a
field, let `B` pair `V` with `W` and separate the vectors of `V`. If neither `x` nor `y` is a
multiple of `u`, there is `w` with `B u w = 0`, `B x w ≠ 0` and `B y w ≠ 0`: neither `B x` nor
`B y` vanishes on the kernel of `B u`, and two proper subspaces do not cover a space. No
finiteness of `V` or `W` is needed, and `u` may be zero. -/
theorem SeparatingLeft.exists_apply_eq_zero_and_apply_ne_zero_and_apply_ne_zero {K V W : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.SeparatingLeft) {u x y : V} (hx : x ∉ K ∙ u)
    (hy : y ∉ K ∙ u) : ∃ w, B u w = 0 ∧ B x w ≠ 0 ∧ B y w ≠ 0 := by
  -- Each of `x` and `y` separately pairs nontrivially with a vector orthogonal to `u`.
  have key {t : V} (ht : t ∉ K ∙ u) : ∃ w, B u w = 0 ∧ B t w ≠ 0 := by
    rcases eq_or_ne u 0 with rfl | hu
    · obtain ⟨w, hw⟩ := hB.exists_apply_ne_zero (x := t) (by simpa using ht)
      exact ⟨w, by simp, hw⟩
    · obtain ⟨w, huw, htw⟩ := hB.exists_apply_eq_and_apply_eq
        ((LinearIndependent.pair_iff' hu).mpr fun a ha =>
          ht (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)) 0 1
      exact ⟨w, huw, htw.trans_ne one_ne_zero⟩
  obtain ⟨w₁, hw₁u, hw₁x⟩ := key hx
  obtain ⟨w₂, hw₂u, hw₂y⟩ := key hy
  by_cases h₁ : B y w₁ = 0
  · by_cases h₂ : B x w₂ = 0
    · exact ⟨w₁ + w₂, by simp [hw₁u, hw₂u], by simpa [h₂] using hw₁x, by simpa [h₁] using hw₂y⟩
    · exact ⟨w₂, hw₂u, h₂, hw₂y⟩
  · exact ⟨w₁, hw₁u, hw₁x, h₁⟩

/-- For adjoint maps, the range of `1 - A` annihilates the fixed points of `B`. -/
theorem pairing_sub_apply_eq_zero {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N]
    [Module R N] {P : M →ₗ[R] N →ₗ[R] R} {A : M → M} {B : N → N}
    (hAB : ∀ x y, P (A x) y = P x (B y)) (x : M) {y : N} (hy : B y = y) :
    P (x - A x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, hAB, hy, sub_self]

/-- For adjoint linear maps and a pairing separating the right space, surjectivity of the
left map implies injectivity of the right map. -/
theorem SeparatingRight.injective_of_surjective_of_adjoint {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    {P : M →ₗ[R] N →ₗ[R] R} (hP : P.SeparatingRight) {T : M →ₗ[R] M} {S : N →ₗ[R] N}
    (hTS : ∀ x y, P (T x) y = P x (S y)) (hT : Function.Surjective T) :
    Function.Injective S := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ hP y fun x ↦ ?_
  obtain ⟨z, rfl⟩ := hT x
  rw [hTS, hy, map_zero]

/-- For a right-separating pairing with a finite-dimensional right space, every linear
functional is a pairing with a vector depending linearly on the functional. -/
theorem SeparatingRight.exists_linearMap_apply_eq {K M V : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P : M →ₗ[K] V →ₗ[K] K} (hP : P.SeparatingRight) :
    ∃ ρ : Module.Dual K V →ₗ[K] M, ∀ ℓ v, P (ρ ℓ) v = ℓ v := by
  have hPsurj : Function.Surjective P := flip_injective_iff₂.mp <|
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ hP v fun x ↦ LinearMap.congr_fun hv x
  obtain ⟨ρ, hρ⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hPsurj)
  exact ⟨ρ, fun ℓ v ↦ LinearMap.congr_fun (LinearMap.congr_fun hρ ℓ) v⟩

/-- **Characters of a left-separating pairing separate vectors.** Over a field, let `B` pair `V`
with `W` and separate the vectors of `V`, and let `ψ` be a nontrivial additive character of `K`.
A vector `u` with `ψ (B u w) = 1` for every `w` is zero: otherwise `B u` is onto `K`, so it takes a
value at which `ψ` is not `1`. -/
theorem SeparatingLeft.eq_zero_of_forall_addChar_apply_eq_one {K V W M : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Monoid M]
    {B : V →ₗ[K] W →ₗ[K] K} (hB : B.SeparatingLeft) {ψ : AddChar K M} (hψ : ψ ≠ 1) {u : V}
    (hu : ∀ w, ψ (B u w) = 1) : u = 0 := by
  refine hB u fun w ↦ by_contra fun hw ↦ hψ ?_
  ext a
  simpa [div_mul_cancel₀ a hw] using hu ((a / B u w) • w)

section DualBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- **Expansion in a dual basis.** For an involution `σ`, a form `B` separating in its first
variable, a finite basis `b` and a dual basis `e` for `B`, every vector is
`x = ∑ j, σ (B x (b j)) • e j`. -/
theorem eq_sum_dualBasis (hσ₂ : ∀ a, σ (σ a) = a) (hB : B.SeparatingLeft) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) {e : ι → V}
    (he : ∀ i j, B (e i) (b j) = if i = j then 1 else 0) (x : V) :
    x = ∑ j, σ (B x (b j)) • e j := by
  rw [← sub_eq_zero]
  refine hB _ fun y ↦ ?_
  have : B (x - ∑ j, σ (B x (b j)) • e j) = 0 := by
    refine b.ext fun k ↦ ?_
    simp [map_sub, map_sum, map_smulₛₗ, hσ₂, he]
  rw [this, LinearMap.zero_apply]

variable {B} in
/-- A dual family `e` of a family `b`, `B (e i) (b j) = δᵢⱼ`, is linearly independent over `K`. -/
theorem linearIndependent_of_apply_eq_ite {ι : Type*} [DecidableEq ι] {b e : ι → V}
    (he : ∀ i j, B (e i) (b j) = if i = j then 1 else 0) : LinearIndependent K e := by
  refine linearIndependent_iff'.2 fun s g hg j hj ↦ (map_eq_zero_iff σ σ.injective).1 ?_
  have h := congrArg (fun x ↦ B x (b j)) hg
  simpa [map_sum, map_smulₛₗ, he, hj] using h

end DualBasis

open Matrix in
/-- **A form with an invertible Gram matrix is left-separating**, for a form semilinear in its
first variable for an injective `σ`: the conjugated coordinates of a vector orthogonal to
everything lie in the left kernel of the Gram matrix. Injectivity is needed: for the endomorphism
`σ : X ↦ 0` of `k[X]`, the form `σ x * y` on `k[X]` has Gram matrix `(1)` but pairs `X` to
zero. -/
theorem separatingLeft_of_isUnit_toMatrix₂ {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] {σ : R →+* R} (hσ : Function.Injective σ)
    {B : M →ₛₗ[σ] M →ₗ[R] R} (b : Module.Basis ι R M) (hB : IsUnit (toMatrix₂ b b B)) :
    B.SeparatingLeft := by
  intro u hu
  have hvec : (σ ∘ b.equivFun u) ᵥ* toMatrix₂ b b B = 0 := by
    ext j
    have h := dotProduct_toMatrix₂_mulVec b b B (b.equivFun u) (Pi.single j 1)
    simpa [hu, vecMul_apply] using h
  have hzero := vecMul_injective_of_isUnit hB (hvec.trans (zero_vecMul _).symm)
  exact b.repr.injective (Finsupp.ext fun i ↦ hσ (by simpa using congrFun hzero i))

end LinearMap
