/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
import TauCeti.Algebra.Algebra.Subalgebra.CodRestrictBase
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.RingTheory.Grassmannian.Dual
import TauCeti.RingTheory.LocalRing.Localization

/-!
# Lifting points of the symplectic incidence scheme to local domains

Let `a : Fin r → Fin (2m)` be the lattice indices of a standard periodic lattice chain that is
self-dual, so that `-a i` is a lattice index for every `i`, let `A` be a commutative ring and
`π ∈ A`. Over an `A`-algebra `B`, consider the families of points `F_i` of `G(m, B^(2m); B)`,
`i ∈ ℤ/r`, such that the `i`th transition of the chain maps `F_{i+1}` into `F_i` and such that `F_i`
and `F_j` are orthogonal for the antidiagonal alternating form `Q` whenever `a j = -a i`. These are
the points over `B` of the symplectic incidence scheme of the chain.

This file proves that such a family over a field `k` lifts to a local domain
(`TauCeti.AlgebraicGeometry.exists_isLocalRing_lift_symplecticChain`): for every prime `𝔮` of `A`
contained in the kernel of `A → k`, there are a local domain `R` over `A`, in which the kernel of
`A → R` is `𝔮`, a surjection `R → k`, and a family over `R` with the same properties that reduces to
the given one. There is no hypothesis on `A` or `π`.

## The proof

Let `s(k)` be the unique index of the transition that rescales the basis vector `e_k`. The proof
uses only the submodules and their elements. A family of submodules `F_i ⊆ B^(2m)`, not
necessarily points of a Grassmannian, *lifts* a family over `k` if every vector of the latter is the
image of a vector of the former. This is enough: over a local ring, vectors that lift a basis of
`F_i` span a point of the Grassmannian, and by duality this point is the whole `i`th submodule.

The proof is an induction on the number of indices `j` for which `e_j` does not lie in all the
`F_i`. It treats all fields over `A` at the same time. Call `j` *free* if neither `e_j` nor
`e_{2m-1-j}` is known to lie in all the `F_i`, and let `n(i, j)` be the number of steps from `i` to
`s(j)`. If all free coordinates vanish on all the `F_i`, then the coordinate subspaces lift the
family. Otherwise let `d` be the minimal value of `n(i, j)` over all `i`, all free `j` and all
`x ∈ F_i` with `x_j ≠ 0`.

* If `d = 0`, there are a free `j` and `f ∈ F_{s(j)}` with `f_j = 1`. The transitions carry `f` to
  vectors `f_i ∈ F_i` with `j`th coordinate `1`. For each `i` there is a transformation `T_i` with
  `T_i e_j = f_i`, and these commute with the transitions of the chain and are compatible with `Q`.
  The preimages `T_i⁻¹(F_i)` contain `e_j`, so they lift by induction, and so do the `F_i`, because
  the `T_i` lift.
* If `d > 0`, let the minimum be attained by `i`, `j` and `x`. There is a free `l` with `s(l) = i`,
  because otherwise the `i`th transition would give `F_{i+1} = F_i`, contradicting the minimality.
  The Siegel transformation over `k[t]` that adds `t x_j e_l` to `x`, and a multiple of
  `e_{2m-1-j}` that makes it symplectic, deforms the family to one over `k(t)`. By minimality the
  deformed family is again compatible with the transitions, and for it the minimum is `0`. So it
  lifts to a domain over `k(t)`, and the elements of this domain whose image in `k(t)` is a
  polynomial can be specialized at `t = 0`.

This follows the strategy of `TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Lift`, which lifts
the points of the incidence scheme without the form: a deformation to a purely transcendental
extension, or the splitting of a summand that lifts.

## Main results

* `TauCeti.AlgebraicGeometry.exists_isLocalRing_lift_symplecticChain`: the lifting theorem.

## References

* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the equations and for the role of lifting points of the special fibre in the proof of
  flatness. The proof of the lifting theorem here is different and does not use the decomposition of
  the special fibre into Schubert varieties.
-/

public section

universe u

open Matrix Module.Grassmannian Polynomial
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

local notation "ω" => toBilin' (JAntidiag _ _)

variable {r m : ℕ}

/-! ### Transformations that move one basis vector -/

section Shear

variable {R : Type*} [CommRing R]

/-- Applying a ring homomorphism to the coordinates of a multiple of a basis vector. -/
private theorem comp_single {S n : Type*} [CommRing S] [DecidableEq n] (f : R →+* S) (j : n)
    (a : R) : f ∘ Pi.single j a = Pi.single j (f a) := by
  ext k
  simp [Pi.single_apply, apply_ite f]

/-- The transformation `x ↦ x + x_j u + (Q(x, v) - Q(e_j, v) x_j) z`, where `z = ± e_{2m-1-j}`
satisfies `Q(x, z) = x_j`. It sends `e_j` to `e_j + u`. For `u = v` with `u_j = 0` it is a Siegel
transformation of the form `Q`. -/
private noncomputable def shear (j : Fin (m + m)) (u v : Fin (m + m) → R) :
    (Fin (m + m) → R) →ₗ[R] Fin (m + m) → R :=
  .id + (LinearMap.proj j).smulRight u +
    (LinearMap.flip ω v - ω (Pi.single j 1) v • LinearMap.proj j).smulRight (JAntidiag m R j)

private theorem shear_apply (j : Fin (m + m)) (u v x : Fin (m + m) → R) :
    shear j u v x = x + x j • u + (ω x v - ω (Pi.single j 1) v * x j) • JAntidiag m R j := by
  simp [shear]

private theorem shear_single {j : Fin (m + m)} (u v : Fin (m + m) → R) :
    shear j u v (Pi.single j 1) = Pi.single j 1 + u := by
  simp [shear_apply]

private theorem shear_single_of_ne {j k : Fin (m + m)} (hk : k ≠ j) (u : Fin (m + m) → R)
    {v : Fin (m + m) → R} (hv : v k.rev = 0) (a : R) :
    shear j u v (Pi.single k a) = Pi.single k a := by
  rw [← mul_one a, ← smul_eq_mul, Pi.single_smul, map_smul]
  simp [shear_apply, toBilin'_JAntidiag_single_left, hv, hk.symm]

private theorem comp_shear {S : Type*} [CommRing S] (f : R →+* S) (j : Fin (m + m))
    (u v x : Fin (m + m) → R) : f ∘ shear j u v x = shear j (f ∘ u) (f ∘ v) (f ∘ x) := by
  ext k
  have h := RingHom.map_toBilin'_apply f (JAntidiag m R)
  simp only [JAntidiag_map] at h
  have h' : f (JAntidiag m R j k) = JAntidiag m S j k := by rw [← JAntidiag_map f, map_apply]
  simp [shear_apply, h, h', comp_single]

/-- The transformations attached to `(u, v)` and `(v, u)` in the two arguments preserve `Q`. -/
private theorem toBilin'_shear {j : Fin (m + m)} {u v : Fin (m + m) → R} (hu : u j = 0)
    (hv : v j = 0) (huv : ω u v = 0) (h : ω (Pi.single j 1) u = ω (Pi.single j 1) v)
    (x y : Fin (m + m) → R) : ω (shear j u v x) (shear j v u y) = ω x y := by
  have := (isAlt_toBilin'_JAntidiag (m := m) R).apply_add_add_smul (z := JAntidiag m R j)
    (by rw [toBilin'_JAntidiag_row, hu]) (by rw [toBilin'_JAntidiag_row, hv]) huv
    (-ω (Pi.single j 1) v) x y
  simpa only [shear_apply, h, toBilin'_JAntidiag_row, neg_mul, ← sub_eq_add_neg] using this

/-- For `l ≠ j`, the Siegel transformation that sends `e_j` to `e_j + t e_l` adds `t x_j` to the
`l`th coordinate. -/
private theorem shear_single_apply_self {j l : Fin (m + m)} (hjl : l ≠ j) (t : R)
    (x : Fin (m + m) → R) :
    shear j (Pi.single l t) (Pi.single l t) x l = x l + t * x j := by
  have ht : (Pi.single l t : Fin (m + m) → R) = t • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hz : (ω x (Pi.single l t) - ω (Pi.single j 1) (Pi.single l t) * x j) *
      JAntidiag m R j l = 0 := by
    rcases eq_or_ne l j.rev with rfl | hlr
    · rw [ht, map_smul, map_smul, toBilin'_JAntidiag_single_right, toBilin'_JAntidiag_single_right,
        Fin.rev_rev, Pi.single_eq_same, smul_eq_mul, smul_eq_mul]
      ring
    · rw [JAntidiag_apply_of_ne_rev R hlr, mul_zero]
  simp [shear_apply, hz, mul_comm t]

end Shear

/-! ### Diagonal matrices of the chain -/

section Diag

variable {R S : Type*} [CommRing R] [CommRing S] (π : R) (s : Fin (m + m) → Fin r)

/-- The diagonal entries of the `i`th transition of a chain that rescales `e_k` at the step `s k`:
the entry at `k` is `π` if `i = s k`, and `1` otherwise. -/
private def stepDiag (i : Fin r) (k : Fin (m + m)) : R := if i = s k then π else 1

/-- The diagonal matrices that carry a vector `f` with `f_j = 1` in the `s j`th submodule to vectors
`f_i` with `j`th coordinate `1` in all the submodules: the entry at `k` is `π` if there are fewer
steps from `i` to `s k` than to `s j`, and `1` otherwise. -/
private def pivotDiag (j : Fin (m + m)) (i : Fin r) (k : Fin (m + m)) : R :=
  if (s k - i).val < (s j - i).val then π else 1

private theorem pivotDiag_self (j : Fin (m + m)) (i : Fin r) : pivotDiag π s j i j = 1 := by
  simp [pivotDiag]

variable {s}

private theorem comp_stepDiag_mul (f : R →+* S) (i : Fin r) (x : Fin (m + m) → R) :
    f ∘ (stepDiag π s i * x) = stepDiag (f π) s i * (f ∘ x) := by
  ext k
  simp [stepDiag, apply_ite f]

private theorem comp_pivotDiag_mul (f : R →+* S) (j : Fin (m + m)) (i : Fin r)
    (x : Fin (m + m) → R) :
    f ∘ (pivotDiag π s j i * x) = pivotDiag (f π) s j i * (f ∘ x) := by
  ext k
  simp [pivotDiag, apply_ite f]

end Diag

section Steps

variable [NeZero r]

private theorem val_sub_add_one_self (i : Fin r) : (i - (i + 1)).val + 1 = r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  rw [sub_add_cancel_left, Fin.coe_neg_one]

private theorem val_sub_add_one {i t : Fin r} (h : i ≠ t) :
    (t - (i + 1)).val + 1 = (t - i).val := by
  have h0 : t - i ≠ 0 := sub_ne_zero.2 h.symm
  rw [← sub_sub, Fin.val_sub_one_of_ne_zero h0]
  exact Nat.sub_add_cancel (Fin.pos_iff_ne_zero.2 h0)

variable {s : Fin (m + m) → Fin r} {c : Fin r}

/-- Duality reverses the numbers of steps. -/
private theorem val_rev_sub (hs : ∀ k, s k.rev = c - 1 - s k) (i : Fin r) (k : Fin (m + m)) :
    (s k.rev - (c - i)).val + (s k - i).val + 1 = r := by
  have h : s k.rev - (c - i) = (s k - i).rev := by
    rw [hs, ← Fin.neg_sub_one]
    abel
  rw [h, Fin.val_rev]
  omega

/-- The numbers of steps from `i` to `s k` and to `s (rev k)` have the same sum for all `k`, up to
the length of the chain. -/
private theorem val_sub_add_val_rev_sub (hs : ∀ k, s k.rev = c - 1 - s k) (i : Fin r)
    (j k : Fin (m + m)) :
    (s k - i).val + (s k.rev - i).val = (s j - i).val + (s j.rev - i).val ∨
      (s k - i).val + (s k.rev - i).val = (s j - i).val + (s j.rev - i).val + r ∨
      (s k - i).val + (s k.rev - i).val + r = (s j - i).val + (s j.rev - i).val := by
  have h : (s k - i) + (s k.rev - i) = (s j - i) + (s j.rev - i) := by rw [hs, hs]; abel
  have := congr_arg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at this
  split_ifs at this <;> omega

variable {R : Type*} [CommRing R] (π : R)

/-- The diagonal matrices `pivotDiag` are compatible with the transitions of the chain. -/
private theorem stepDiag_mul_pivotDiag (j : Fin (m + m)) (i : Fin r) (k : Fin (m + m)) :
    stepDiag π s i k * pivotDiag π s j (i + 1) k = stepDiag π s i j * pivotDiag π s j i k := by
  have := (s k - (i + 1)).isLt
  have := (s j - (i + 1)).isLt
  have hr := val_sub_add_one_self i
  by_cases hik : i = s k <;> by_cases hij : i = s j
  · simp [stepDiag, pivotDiag, ← hik, ← hij]
  · have h := val_sub_add_one hij
    rw [stepDiag, stepDiag, ite_eq_left hik, ite_eq_right hij, pivotDiag, pivotDiag, ← hik,
      ite_eq_right (by omega), ite_eq_left (by rw [sub_self, Fin.val_zero]; omega), mul_comm]
  · have h := val_sub_add_one hik
    rw [stepDiag, stepDiag, ite_eq_right hik, ite_eq_left hij, pivotDiag, pivotDiag, ← hij,
      ite_eq_left (by omega), ite_eq_right (by simp), mul_comm]
  · simp only [stepDiag, ite_eq_right hik, ite_eq_right hij, pivotDiag, ← val_sub_add_one hik,
      ← val_sub_add_one hij, Nat.add_lt_add_iff_right]

private theorem stepDiag_rev (hs : ∀ k, s k.rev = c - 1 - s k) (i : Fin r) (k : Fin (m + m)) :
    stepDiag π s (c - (i + 1)) k.rev = stepDiag π s i k := by
  have : c - (i + 1) = s k.rev ↔ i = s k := by
    rw [hs, sub_sub, add_comm i 1, sub_right_inj, add_right_inj]
  simp only [stepDiag, this]

private theorem pivotDiag_rev (hs : ∀ k, s k.rev = c - 1 - s k) (j : Fin (m + m)) (i : Fin r)
    (k : Fin (m + m)) : pivotDiag π s j (c - i) k.rev =
      if (s j.rev - i).val < (s k - i).val then π else 1 := by
  have h1 := val_rev_sub hs i k
  have h2 := val_rev_sub hs i j.rev
  rw [Fin.rev_rev] at h2
  exact if_congr (by omega) rfl rfl

private theorem pivotDiag_mul_rev (hs : ∀ k, s k.rev = c - 1 - s k) (j : Fin (m + m)) (i : Fin r)
    (k : Fin (m + m)) : pivotDiag π s j i k * pivotDiag π s j (c - i) k.rev =
      pivotDiag π s j i k.rev * pivotDiag π s j (c - i) k := by
  nth_rw 4 [← Fin.rev_rev k]
  rw [pivotDiag_rev π hs, pivotDiag_rev π hs, pivotDiag, pivotDiag]
  have := val_sub_add_val_rev_sub hs i j k
  have := (s k - i).isLt
  have := (s j - i).isLt
  have := (s k.rev - i).isLt
  have := (s j.rev - i).isLt
  split_ifs <;> first | rfl | omega | simp

/-! ### The transformations of the pivot step -/

/-- The transformation at the index `i` attached to `h` with `h_j = 0`: it sends `e_j` to
`e_j + pivotDiag i * h`. -/
private noncomputable def pivotShear (s : Fin (m + m) → Fin r) (c : Fin r) (j : Fin (m + m))
    (h : Fin (m + m) → R) (i : Fin r) : (Fin (m + m) → R) →ₗ[R] Fin (m + m) → R :=
  shear j (pivotDiag π s j i * h) (pivotDiag π s j (c - i) * h)

variable {j : Fin (m + m)} {h : Fin (m + m) → R}

/-- The transformations at `i` and at the dual index `c - i` preserve `Q`. -/
private theorem toBilin'_pivotShear (hs : ∀ k, s k.rev = c - 1 - s k) (hj : h j = 0) (i : Fin r)
    (x y : Fin (m + m) → R) :
    ω (pivotShear π s c j h i x) (pivotShear π s c j h (c - i) y) = ω x y := by
  rw [pivotShear, pivotShear, sub_sub_cancel]
  refine toBilin'_shear (by simp [hj]) (by simp [hj])
    (toBilin'_JAntidiag_mul_mul_self (pivotDiag_mul_rev π hs j i) h) ?_ x y
  have := pivotDiag_mul_rev π hs j i j
  simp only [pivotDiag_self, one_mul, mul_one] at this
  simp [toBilin'_JAntidiag_single_left, this]

/-- The transformations commute with the transitions of the chain. -/
private theorem stepDiag_mul_pivotShear (hs : ∀ k, s k.rev = c - 1 - s k) (i : Fin r)
    (x : Fin (m + m) → R) :
    stepDiag π s i * pivotShear π s c j h (i + 1) x =
      pivotShear π s c j h i (stepDiag π s i * x) := by
  have hform (x : Fin (m + m) → R) : ω (stepDiag π s i * x) (pivotDiag π s j (c - i) * h) =
      stepDiag π s i j.rev * ω x (pivotDiag π s j (c - (i + 1)) * h) := by
    rw [toBilin'_JAntidiag_mul_mul (c' := fun _ ↦ stepDiag π s i j.rev)
      (d' := pivotDiag π s j (c - (i + 1))) fun k ↦ ?_]
    · have : (fun _ ↦ stepDiag π s i j.rev) * x = stepDiag π s i j.rev • x := by ext; simp
      rw [this, map_smul, LinearMap.smul_apply, smul_eq_mul]
    · have := stepDiag_mul_pivotDiag π j (c - (i + 1)) k.rev (s := s)
      rw [stepDiag_rev π hs, sub_add_eq_sub_sub, sub_add_cancel] at this
      rw [this, ← stepDiag_rev π hs i j.rev, Fin.rev_rev, sub_add_eq_sub_sub]
  have hsingle : stepDiag π s i * Pi.single j 1 = stepDiag π s i j • Pi.single j 1 := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  have h2 := hform (Pi.single j 1)
  rw [hsingle, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  ext k
  have h1 := stepDiag_mul_pivotDiag π j i k (s := s)
  have h3 : stepDiag π s i k * JAntidiag m R j k = stepDiag π s i j.rev * JAntidiag m R j k := by
    by_cases hk : k = j.rev
    · rw [hk]
    · rw [JAntidiag_apply_of_ne_rev R hk, mul_zero, mul_zero]
  simp only [pivotShear, shear_apply, hform, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination x j * h k * h1 + x j * JAntidiag m R j k * h2 +
    (ω x (pivotDiag π s j (c - (i + 1)) * h) -
      ω (Pi.single j 1) (pivotDiag π s j (c - (i + 1)) * h) * x j) * h3

omit [NeZero r] in
private theorem comp_pivotShear {S : Type*} [CommRing S] (f : R →+* S) (i : Fin r)
    (x : Fin (m + m) → R) :
    f ∘ pivotShear π s c j h i x = pivotShear (f π) s c j (f ∘ h) i (f ∘ x) := by
  rw [pivotShear, comp_shear, comp_pivotDiag_mul, comp_pivotDiag_mul, pivotShear]

end Steps

/-! ### Chains and their lifts -/

section Chain

/-- The equations of a point of the symplectic incidence scheme, for a family of submodules `F i`:
the `i`th transition maps `F (i + 1)` into `F i`, and `F i` is orthogonal to `F (c - i)`. -/
private structure IsOrthogonalChain [NeZero r] {R : Type*} [CommRing R] (π : R)
    (s : Fin (m + m) → Fin r) (c : Fin r) (F : Fin r → Submodule R (Fin (m + m) → R)) : Prop where
  stepDiag_mul_mem : ∀ i, ∀ x ∈ F (i + 1), stepDiag π s i * x ∈ F i
  eq_zero : ∀ i, ∀ x ∈ F i, ∀ y ∈ F (c - i), ω x y = 0

/-- The family of the submodules spanned by the images of the vectors of `F i`. -/
private def mapChain {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Fin r → Submodule R (Fin (m + m) → R)) (i : Fin r) : Submodule S (Fin (m + m) → S) :=
  Submodule.span S ((f ∘ ·) '' (F i : Set (Fin (m + m) → R)))

variable [NeZero r] {s : Fin (m + m) → Fin r} {c : Fin r}

private theorem IsOrthogonalChain.map {R S : Type*} [CommRing R] [CommRing S] {π : R}
    {F : Fin r → Submodule R (Fin (m + m) → R)} (hF : IsOrthogonalChain π s c F) (f : R →+* S) :
    IsOrthogonalChain (f π) s c (mapChain f F) where
  stepDiag_mul_mem i x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, hF.stepDiag_mul_mem i x hx, comp_stepDiag_mul π f i x⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
    | smul a x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ a hx
  eq_zero i x hx y hy := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      rw [← JAntidiag_map f, ← RingHom.map_toBilin'_apply, hF.eq_zero i x hx y hy, map_zero]
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ hx hy => simp [hx, hy]
    | add_right x y z _ _ _ hx hy => simp [hx, hy]
    | smul_left a x y _ _ h => simp [h]
    | smul_right a x y _ _ h => simp [h]

variable {A k : Type u} [CommRing A] [Field k] [Algebra A k] {π : A} {𝔮 : Ideal A}

/-- The family `F` over the field `k` lifts to a family `F'` satisfying the equations of the chain
over a domain that is an `A`-algebra with kernel `𝔮` and surjects onto `k`: every vector of `F i` is
the image of a vector of `F' i`. -/
private def HasLift (π : A) (𝔮 : Ideal A) (s : Fin (m + m) → Fin r) (c : Fin r)
    (F : Fin r → Submodule k (Fin (m + m) → k)) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra A R) (f : R →ₐ[A] k)
    (F' : Fin r → Submodule R (Fin (m + m) → R)), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ IsOrthogonalChain (algebraMap A R π) s c F' ∧
      ∀ i, ∀ x ∈ F i, ∃ x' ∈ F' i, f ∘ x' = x

variable {F : Fin r → Submodule k (Fin (m + m) → k)}

/-- The domain can be replaced by its localization at the kernel of the map to `k`. -/
private theorem HasLift.exists_isLocalRing (h : HasLift π 𝔮 s c F) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k) (F' : Fin r → Submodule R (Fin (m + m) → R)), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ IsOrthogonalChain (algebraMap A R π) s c F' ∧
      ∀ i, ∀ x ∈ F i, ∃ x' ∈ F' i, f ∘ x' = x := by
  obtain ⟨R, _, _, _, f, F', hf, hker, hF', hfF⟩ := h
  obtain ⟨L, _, _, _, _, i, g, hi, rfl⟩ := f.exists_isLocalRing_comp_eq
  refine ⟨L, _, inferInstance, inferInstance, _, g, mapChain (i : R →+* L) F', fun y ↦ ?_, ?_, ?_,
    fun l x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨i x, rfl⟩
  · rw [← hker, ← i.comp_algebraMap]
    exact RingHom.ker_comp_of_injective _ hi
  · simpa using hF'.map (i : R →+* L)
  · obtain ⟨x', hx', rfl⟩ := hfF l x hx
    exact ⟨i ∘ x', Submodule.subset_span ⟨x', hx', rfl⟩, rfl⟩

/-- **Specialization.** Suppose that the family `G` over `k(t)` lifts and that every vector of `F i`
is the value at `t = 0` of a vector of polynomials in `G i`. Then `F` lifts: restrict the lift of
`G` to the elements whose image in `k(t)` lies in `k[t]`. -/
private theorem HasLift.of_eval
    {G : Fin r → Submodule (FractionRing k[X]) (Fin (m + m) → FractionRing k[X])}
    (hG : HasLift π 𝔮 s c G) (h : ∀ i, ∀ x ∈ F i, ∃ p : Fin (m + m) → k[X],
      algebraMap k[X] (FractionRing k[X]) ∘ p ∈ G i ∧ evalRingHom 0 ∘ p = x) :
    HasLift π 𝔮 s c F := by
  obtain ⟨R, _, _, _, f, F', hf, hker, hF', hfF⟩ := hG
  obtain ⟨S, g, hg⟩ := f.exists_subalgebra_apply_eq
    (i := IsScalarTower.toAlgHom A k[X] (FractionRing k[X])) (IsFractionRing.injective _ _)
    ((aeval (0 : k)).restrictScalars A)
  let ι : (Fin (m + m) → S) →ₗ[S] Fin (m + m) → R := (Algebra.linearMap S R).compLeft _
  have hι (x : Fin (m + m) → S) : ι x = (S.val : S →+* R) ∘ x := rfl
  refine ⟨S, inferInstance, inferInstance, inferInstance, g,
    fun i ↦ ((F' i).restrictScalars S).comap ι, fun a ↦ ?_, ?_, ⟨fun i x hx ↦ ?_, ?_⟩,
    fun i x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hf (algebraMap k[X] _ (C a))
    obtain ⟨hx', h⟩ := hg x (C a) hx
    exact ⟨⟨x, hx'⟩, by simpa using h⟩
  · rw [← hker, ← S.val.comp_algebraMap]
    exact (RingHom.ker_comp_of_injective _ Subtype.val_injective).symm
  · rw [Submodule.mem_comap, hι, comp_stepDiag_mul]
    exact hF'.stepDiag_mul_mem i _ hx
  · refine fun i x hx y hy ↦ Subtype.val_injective ?_
    have := RingHom.map_toBilin'_apply (S.val : S →+* R) (JAntidiag m S) x y
    rw [JAntidiag_map] at this
    exact this.trans (hF'.eq_zero i _ hx _ hy)
  · obtain ⟨p, hp, rfl⟩ := h i x hx
    obtain ⟨x', hx', hx'p⟩ := hfF i _ hp
    choose hS hgS using fun l ↦ hg (x' l) (p l) (congr_fun hx'p l)
    exact ⟨fun l ↦ ⟨x' l, hS l⟩, hx', funext fun l ↦ (hgS l).trans (by simp [coe_aeval_eq_eval])⟩

/-- A family contained in the coordinate subspaces of a set `S` of indices that is disjoint from its
reverse lifts to these coordinate subspaces. -/
private theorem hasLift_of_forall_eq_zero [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    {S : Finset (Fin (m + m))} (hS : ∀ j ∈ S, j.rev ∉ S)
    (h : ∀ i, ∀ x ∈ F i, ∀ j ∉ S, x j = 0) : HasLift π 𝔮 s c F := by
  obtain ⟨R, _, _, _, _, f, hf, hker⟩ := Ideal.exists_isLocalRing_ker_algebraMap_eq h𝔮
  refine ⟨R, _, inferInstance, _, f, fun _ ↦ Submodule.pi (↑S)ᶜ fun _ ↦ ⊥, hf, hker,
    ⟨fun _ x hx j hj ↦ ?_, fun _ x hx y hy ↦ ?_⟩, fun i x hx ↦ ?_⟩
  · have : x j = 0 := by simpa using hx j hj
    simp [this]
  · have key (j : Fin (m + m)) : x j * y j.rev = 0 := by
      by_cases hj : j ∈ S
      · rw [(Submodule.mem_bot R).1 (hy j.rev (by simpa using hS j hj)), mul_zero]
      · rw [(Submodule.mem_bot R).1 (hx j (by simpa using hj)), zero_mul]
    rw [toBilin'_JAntidiag_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 := key (j.castAdd m)
    have h2 := key (j.rev.addNat m)
    simp only [Fin.rev_castAdd, Fin.rev_addNat, Fin.rev_rev] at h1 h2
    rw [h1, h2, sub_zero]
  · choose g hg using hf
    refine ⟨fun j ↦ if j ∈ S then g (x j) else 0, fun j hj ↦ ?_, funext fun j ↦ ?_⟩
    · simp [show j ∉ S by simpa using hj]
    · by_cases hj : j ∈ S <;> simp [hj, hg, h i x hx]

/-- The transformations of the pivot step lift, so a family lifts if its preimages do. -/
private theorem HasLift.of_comap_pivotShear (hs : ∀ k, s k.rev = c - 1 - s k) {j : Fin (m + m)}
    {h : Fin (m + m) → k} (hj : h j = 0)
    (hF : HasLift π 𝔮 s c fun i ↦ (F i).comap (pivotShear (algebraMap A k π) s c j h i))
    (hsurj : ∀ i, Function.Surjective (pivotShear (algebraMap A k π) s c j h i)) :
    HasLift π 𝔮 s c F := by
  obtain ⟨R, _, _, _, f, F', hf, hker, hF', hfF⟩ := hF
  obtain ⟨h', rfl⟩ := hf.comp_left h
  -- lift `h` to a vector with `j`th coordinate zero
  let h₀ := h' - Pi.single j (h' j)
  have hh₀ : f ∘ h₀ = f ∘ h' := by
    ext l
    rcases eq_or_ne l j with rfl | hl
    · simpa [h₀] using hj.symm
    · simp [h₀, hl]
  refine ⟨R, _, inferInstance, _, f,
    fun i ↦ (F' i).map (pivotShear (algebraMap A R π) s c j h₀ i), hf, hker,
    ⟨?_, ?_⟩, fun i x hx ↦ ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩
    exact ⟨_, hF'.stepDiag_mul_mem i x hx, (stepDiag_mul_pivotShear _ hs i x).symm⟩
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [toBilin'_pivotShear _ hs (by simp [h₀]), hF'.eq_zero i x hx y hy]
  · obtain ⟨x, rfl⟩ := hsurj i x
    obtain ⟨x', hx', rfl⟩ := hfF i x hx
    refine ⟨_, ⟨x', hx', rfl⟩, ?_⟩
    simpa [hh₀] using comp_pivotShear (algebraMap A R π) (f : R →+* k) i x' (s := s) (c := c)
      (j := j) (h := h₀)

/-! ### Chains of dimension `m` over a field -/

/-- A family over a field that satisfies the equations of the chain and consists of subspaces of
dimension `m`. By duality, `F i` is then the orthogonal of `F (c - i)`. -/
private structure IsLagrangianChain (π : k) (s : Fin (m + m) → Fin r) (c : Fin r)
    (F : Fin r → Submodule k (Fin (m + m) → k)) : Prop extends IsOrthogonalChain π s c F where
  finrank_eq : ∀ i, Module.finrank k (F i) = m

omit [NeZero r] in
/-- An endomorphism with a left adjoint inverse up to `Q` is bijective. -/
private theorem bijective_of_toBilin'_eq {T T' : (Fin (m + m) → k) →ₗ[k] Fin (m + m) → k}
    (h : ∀ x y, ω (T x) (T' y) = ω x y) : Function.Bijective T := by
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun x hx ↦
    (map_eq_zero_iff _ (isPerfPair_toBilin'_JAntidiag k).bijective_left.injective).1 <|
      LinearMap.ext fun y ↦ by
        rw [← h, hx, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

section Lagrangian

variable {π : k}

private theorem IsLagrangianChain.mem (hF : IsLagrangianChain π s c F) {i : Fin r}
    {x : Fin (m + m) → k} (hx : ∀ y ∈ F (c - i), ω x y = 0) : x ∈ F i := by
  have hrefl := (isAlt_toBilin'_JAntidiag (m := m) k).isRefl
  have hle : F i ≤ LinearMap.BilinForm.orthogonal ω (F (c - i)) := fun x hx y hy ↦
    hrefl _ _ (hF.eq_zero i x hx y hy)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.BilinForm.finrank_orthogonal (isPerfPair_toBilin'_JAntidiag k).nondegenerate,
      hF.finrank_eq, hF.finrank_eq]
    simp)]
  exact fun y hy ↦ hrefl _ _ (hx y hy)

/-- If `e_j` lies in all the submodules, the coordinate at `rev j` vanishes on them. -/
private theorem IsOrthogonalChain.apply_rev_eq_zero (hF : IsOrthogonalChain π s c F)
    {j : Fin (m + m)} (hj : ∀ i, Pi.single j 1 ∈ F i) {i : Fin r} {x : Fin (m + m) → k}
    (hx : x ∈ F i) : x j.rev = 0 := by
  have h := hF.eq_zero (c - i) _ (hj _) x (by rwa [sub_sub_cancel])
  rw [toBilin'_JAntidiag_single_left] at h
  exact (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul_eq_one (JAntidiag_rev_mul_self k j))

private theorem IsOrthogonalChain.pivotDiag_mul_mem (hF : IsOrthogonalChain π s c F)
    {j : Fin (m + m)} {x : Fin (m + m) → k} (hx : x ∈ F (s j)) (i : Fin r) :
    pivotDiag π s j i * x ∈ F i := by
  induction hn : (s j - i).val generalizing i with
  | zero =>
    obtain rfl : s j = i := sub_eq_zero.1 (Fin.ext hn)
    convert hx using 1
    ext k
    simp [pivotDiag]
  | succ n ih =>
    have hij : i ≠ s j := by rintro rfl; simp at hn
    convert hF.stepDiag_mul_mem i _ (ih (i + 1) (by have := val_sub_add_one hij; omega)) using 1
    ext k
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← mul_assoc, stepDiag_mul_pivotDiag, stepDiag,
      ite_eq_right hij, one_mul]

end Lagrangian

/-- **The pivot step.** Suppose that `j` is free and that `x_j ≠ 0` for some vector `x` of the
submodule at the step `s j`. If all families that contain `e_j` and the basis vectors with index in
`S` lift, then so does `F`. -/
private theorem HasLift.of_apply_ne_zero (hs : ∀ k, s k.rev = c - 1 - s k)
    (hF : IsLagrangianChain (algebraMap A k π) s c F) {S : Finset (Fin (m + m))}
    (hS : ∀ l ∈ S, ∀ i, Pi.single l 1 ∈ F i) {j : Fin (m + m)} (hj : j ∉ S) (hj' : j.rev ∉ S)
    {x : Fin (m + m) → k} (hx : x ∈ F (s j)) (hxj : x j ≠ 0)
    (ih : ∀ F' : Fin r → Submodule k (Fin (m + m) → k),
      IsLagrangianChain (algebraMap A k π) s c F' →
        (∀ l ∈ insert j S, ∀ i, Pi.single l 1 ∈ F' i) → HasLift π 𝔮 s c F') :
    HasLift π 𝔮 s c F := by
  wlog hx1 : x j = 1 generalizing x
  · exact this (Submodule.smul_mem _ (x j)⁻¹ hx) (by simp [hxj]) (by simp [hxj])
  let h := x - Pi.single j 1
  have hj0 : h j = 0 := by simp [h, hx1]
  have hT (i : Fin r) : Function.Bijective (pivotShear (algebraMap A k π) s c j h i) :=
    bijective_of_toBilin'_eq (toBilin'_pivotShear _ hs hj0 i)
  refine .of_comap_pivotShear hs hj0 (ih _ ⟨⟨fun i y hy ↦ ?_, fun i y hy z hz ↦ ?_⟩, fun i ↦ ?_⟩
    fun l hl i ↦ ?_) fun i ↦ (hT i).surjective
  · rw [Submodule.mem_comap, ← stepDiag_mul_pivotShear _ hs]
    exact hF.stepDiag_mul_mem i _ hy
  · rw [← toBilin'_pivotShear _ hs hj0 i y z]
    exact hF.eq_zero i _ hy _ hz
  · exact (LinearEquiv.finrank_eq (.ofSubmodule' (.ofBijective _ (hT i)) (F i))).trans
      (hF.finrank_eq i)
  · rw [Submodule.mem_comap, pivotShear]
    rcases Finset.mem_insert.1 hl with rfl | hlS
    · rw [shear_single]
      convert hF.pivotDiag_mul_mem hx i using 1
      ext k
      by_cases hk : k = l
      · subst hk; simp [h, hx1, pivotDiag_self]
      · simp [h, hk]
    · have hne : l.rev ≠ j := fun h ↦ hj' (by rwa [← h, Fin.rev_rev])
      rw [shear_single_of_ne (by rintro rfl; exact hj hlS) _
        (by simp [h, hne, hF.apply_rev_eq_zero (hS l hlS) hx])]
      exact hS l hlS i

/-! ### The deformation step -/

omit [NeZero r] in
/-- A Siegel transformation carries a submodule `G` to a submodule compatible with a transition, if
`G` contains the two correction terms that measure how far the transformation is from commuting with
the transition. -/
private theorem stepDiag_mul_shear_mem_map {R : Type*} [CommRing R] {π t : R}
    {G : Submodule R (Fin (m + m) → R)} {i : Fin r} {x : Fin (m + m) → R} {j l : Fin (m + m)}
    (hjl : l ≠ j) (hx : stepDiag π s i * x ∈ G)
    (h1 : Pi.single l (x j * (stepDiag π s i l - stepDiag π s i j)) ∈ G)
    (h2 : Pi.single j.rev (x l.rev * (stepDiag π s i j.rev - stepDiag π s i l.rev)) ∈ G) :
    stepDiag π s i * shear j (Pi.single l t) (Pi.single l t) x ∈
      G.map (shear j (Pi.single l t) (Pi.single l t)) := by
  have hrev (p : Fin (m + m)) : p.rev ≠ p := (p.ne_rev_of_even ⟨m, rfl⟩).symm
  -- the transformation fixes the multiples of `e_l` and `e_(rev j)`
  have hT {p : Fin (m + m)} (hp : p ≠ j) (hpl : p.rev ≠ l) (a : R) :
      shear j (Pi.single l t) (Pi.single l t) (Pi.single p a) = Pi.single p a :=
    shear_single_of_ne hp _ (by simp [hpl]) a
  have ht : (Pi.single l t : Fin (m + m) → R) = t • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  by_cases hlj : l = j.rev
  · refine ⟨_, add_mem hx (G.smul_mem t h1), ?_⟩
    subst hlj
    rw [map_add, map_smul, hT hjl (by simpa using (hrev j).symm)]
    ext p
    simp only [shear_apply, ht, map_smul, toBilin'_JAntidiag_single_right, Fin.rev_rev]
    by_cases hp : p = j.rev
    · subst hp; simp; ring
    · simp [hp, JAntidiag_apply_of_ne_rev R hp]
  · refine ⟨_, add_mem (add_mem hx (G.smul_mem t h1))
      (G.smul_mem (t * JAntidiag m R l.rev l * JAntidiag m R j j.rev) h2), ?_⟩
    rw [map_add, map_add, map_smul, map_smul, hT hjl (hrev l), hT (hrev j)
      (by simpa using hjl.symm)]
    have hlj' : l.rev ≠ j := fun h ↦ hlj (by rw [← h, Fin.rev_rev])
    ext p
    simp only [shear_apply, ht, map_smul, toBilin'_JAntidiag_single_right]
    by_cases hp : p = j.rev
    · subst hp; simp [hlj', Ne.symm hlj]; ring
    · by_cases hpl : p = l
      · subst hpl; simp [hp, JAntidiag_apply_of_ne_rev R hp, hlj']; ring
      · simp [hp, hpl, JAntidiag_apply_of_ne_rev R hp]

/-- The containments of the correction terms extend to the spans over an extension of scalars. -/
private theorem single_mem_mapChain {K : Type*} [Field K] (f : k →+* K) {π : k}
    {p q : Fin (m + m)} (h : ∀ i, ∀ x ∈ F (i + 1),
      Pi.single q (x p * (stepDiag π s i q - stepDiag π s i p)) ∈ F i)
    (i : Fin r) {x : Fin (m + m) → K} (hx : x ∈ mapChain f F (i + 1)) :
    Pi.single q (x p * (stepDiag (f π) s i q - stepDiag (f π) s i p)) ∈ mapChain f F i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    refine Submodule.subset_span ⟨_, h i x hx, ?_⟩
    simp [comp_single, stepDiag, apply_ite f]
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul, Pi.single_add] using add_mem hx hy
  | smul a x _ hx => simpa [mul_assoc, ← Pi.single_smul] using Submodule.smul_mem _ a hx

/-- **The deformation step.** Let `x` be a vector of the submodule at the step `s l` with `x_j ≠ 0`
and `x_l = 0`, for free `j` and `l`. If `F` contains the correction terms, then the Siegel
transformation over `k(t)` with `e_j ↦ e_j + t e_l` deforms `F` to a family over `k(t)` with a
vector at the step `s l` whose `l`th coordinate does not vanish. If such families lift, then so
does `F`. -/
private theorem HasLift.of_deformation
    (hF : IsLagrangianChain (algebraMap A k π) s c F) {S : Finset (Fin (m + m))}
    (hS : ∀ l ∈ S, ∀ i, Pi.single l 1 ∈ F i) {j l : Fin (m + m)} (hj : j ∉ S) (hl : l.rev ∉ S)
    {x : Fin (m + m) → k} (hx : x ∈ F (s l)) (hxj : x j ≠ 0) (hxl : x l = 0)
    (hjl : ∀ i, ∀ x ∈ F (i + 1), Pi.single l
      (x j * (stepDiag (algebraMap A k π) s i l - stepDiag (algebraMap A k π) s i j)) ∈ F i)
    (hlj : ∀ i, ∀ x ∈ F (i + 1), Pi.single j.rev (x l.rev *
      (stepDiag (algebraMap A k π) s i j.rev - stepDiag (algebraMap A k π) s i l.rev)) ∈ F i)
    (ih : ∀ G : Fin r → Submodule (FractionRing k[X]) (Fin (m + m) → FractionRing k[X]),
      IsLagrangianChain (algebraMap A _ π) s c G → (∀ l ∈ S, ∀ i, Pi.single l 1 ∈ G i) →
        (∃ y ∈ G (s l), y l ≠ 0) → HasLift π 𝔮 s c G) :
    HasLift π 𝔮 s c F := by
  let K := FractionRing k[X]
  let t : K := algebraMap k[X] K X
  have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] K)).2 X_ne_zero
  have hne : l ≠ j := by rintro rfl; exact hxj hxl
  rw [IsScalarTower.algebraMap_apply A k K] at ih
  let T := shear j (Pi.single l t) (Pi.single l t)
  have hform (x y : Fin (m + m) → K) : ω (T x) (T y) = ω x y :=
    toBilin'_shear (by simp [hne.symm]) (by simp [hne.symm])
      ((isAlt_toBilin'_JAntidiag K).self_eq_zero _) rfl x y
  have hFK := hF.toIsOrthogonalChain.map (algebraMap k K)
  refine .of_eval (ih (fun i ↦ (mapChain (algebraMap k K) F i).map T)
    ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩ (fun a ha i ↦ ?_) ?_) fun i x hx ↦ ?_
  · rintro i _ ⟨x, hx, rfl⟩
    exact stepDiag_mul_shear_mem_map hne (hFK.stepDiag_mul_mem i x hx)
      (single_mem_mapChain _ hjl i hx) (single_mem_mapChain _ hlj i hx)
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hform, hFK.eq_zero i x hx y hy]
  · exact (LinearEquiv.finrank_map_eq (.ofBijective T (bijective_of_toBilin'_eq hform)) _).trans
      ((finrank_span_image_algebraMap_comp (F i)).trans (hF.finrank_eq i))
  · refine ⟨Pi.single a 1, Submodule.subset_span ⟨_, hS a ha i, by simp [comp_single]⟩,
      shear_single_of_ne (by rintro rfl; exact hj ha) _ ?_ _⟩
    have : a.rev ≠ l := by rintro rfl; exact hl (by rwa [Fin.rev_rev])
    simp [this]
  · refine ⟨_, ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rw [shear_single_apply_self hne]
    simp [hxl, hxj, ht]
  · have h1 : algebraMap k[X] K ∘ C ∘ x = algebraMap k K ∘ x :=
      funext fun p ↦ (IsScalarTower.algebraMap_apply k k[X] K (x p)).symm
    have h2 : evalRingHom (0 : k) ∘ C ∘ x = x := by ext; simp
    refine ⟨shear j (Pi.single l X) (Pi.single l X) (C ∘ x), ⟨algebraMap k K ∘ x,
      Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
    · rw [comp_shear, h1, comp_single]
    · rw [comp_shear, h2, comp_single]
      simp [shear_apply]

/-! ### The induction -/

section Minimal

variable {π : k} {S : Finset (Fin (m + m))} {n : ℕ}

/-- Let `n > 0` be a lower bound for the number of steps from `i` to `s j` over all `x ∈ F i` with a
nonzero coordinate at a free `j`. Then `F` contains the correction terms of the deformation step for
free `p` and `q` with `n` steps from `s q` to `s p`. -/
private theorem IsLagrangianChain.single_mem (hs : ∀ k, s k.rev = c - 1 - s k)
    (hF : IsLagrangianChain π s c F) (hn : 0 < n)
    (hmin : ∀ i, ∀ x ∈ F i, ∀ j ∉ S, x j ≠ 0 → n ≤ (s j - i).val) {p q : Fin (m + m)}
    (hp : p ∉ S) (hq : q.rev ∉ S) (hpq : (s p - s q).val = n) (i : Fin r) {x : Fin (m + m) → k}
    (hx : x ∈ F (i + 1)) :
    Pi.single q (x p * (stepDiag π s i q - stepDiag π s i p)) ∈ F i := by
  have hne : s q ≠ s p := by rintro h; simp [h] at hpq; omega
  have h1 := val_sub_add_one hne
  by_cases hiq : i = s q
  · -- the coordinate `x p` vanishes by minimality
    have : x p = 0 := by
      by_contra h
      have := hmin _ x hx p hp h
      rw [hiq] at this
      omega
    simp [this]
  by_cases hip : i = s p
  · -- by minimality the coordinate at `rev q` vanishes on the orthogonal of `F i`
    refine hF.mem fun y hy ↦ ?_
    have : y q.rev = 0 := by
      by_contra h
      have h2 := hmin _ y hy _ hq h
      have h3 := val_rev_sub hs i q
      have h4 := Fin.val_add_eq_ite (s q - s p) (s p - s q)
      rw [sub_add_sub_cancel, sub_self, Fin.val_zero] at h4
      rw [hip] at h2 h3
      split_ifs at h4 <;> omega
    rw [← mul_one (x p * _), ← smul_eq_mul, Pi.single_smul, map_smul, LinearMap.smul_apply,
      toBilin'_JAntidiag_single_left, this, mul_zero, smul_zero]
  · simp [stepDiag, hiq, hip]

/-- If the lower bound `n > 0` is attained at the index `i`, then the `i`th transition rescales a
free basis vector. -/
private theorem IsLagrangianChain.exists_notMem (hF : IsLagrangianChain π s c F)
    (hS : ∀ l ∈ S, ∀ i, Pi.single l 1 ∈ F i) (hn : 0 < n)
    (hmin : ∀ i, ∀ x ∈ F i, ∀ j ∉ S, x j ≠ 0 → n ≤ (s j - i).val) {i : Fin r}
    {x : Fin (m + m) → k} (hx : x ∈ F i) {j : Fin (m + m)} (hj : j ∉ S) (hxj : x j ≠ 0)
    (hij : (s j - i).val = n) : ∃ l ∉ S, l.rev ∉ S ∧ s l = i := by
  by_contra! h
  -- otherwise `F (i + 1) = F i`, as the transition changes a vector `y` only at the indices in `S`
  have hle : F (i + 1) ≤ F i := fun y hy ↦ by
    have hsum : stepDiag π s i * y - y = ∑ l ∈ S, Pi.single l ((stepDiag π s i * y - y) l) := by
      ext a
      rw [Finset.sum_apply]
      simp only [Pi.single_apply, Finset.sum_ite_eq]
      split_ifs with ha
      · rfl
      by_cases hai : i = s a
      · have : y a = 0 := by
          by_cases har : a.rev ∈ S
          · simpa using hF.apply_rev_eq_zero (hS _ har) hy
          · exact absurd hai.symm (h a ha har)
        simp [this]
      · simp [stepDiag, hai]
    rw [← sub_sub_cancel (stepDiag π s i * y) y, hsum]
    refine sub_mem (hF.stepDiag_mul_mem i y hy) (sum_mem fun l hl ↦ ?_)
    rw [← mul_one ((stepDiag π s i * y - y) l), ← smul_eq_mul, Pi.single_smul]
    exact Submodule.smul_mem _ _ (hS l hl i)
  have hF' := Submodule.eq_of_le_of_finrank_eq hle
    ((hF.finrank_eq _).trans (hF.finrank_eq _).symm)
  have h1 := hmin _ x (hF' ▸ hx) j hj hxj
  have h2 := val_sub_add_one (i := i) (t := s j) (by rintro rfl; simp at hij; omega)
  omega

end Minimal

/-- Over every field `k` over `A`, the families of dimension `m` that contain all but `n` of the
basis vectors lift. -/
private def LiftsAll (π : A) (𝔮 : Ideal A) (s : Fin (m + m) → Fin r) (c : Fin r) (n : ℕ) : Prop :=
  ∀ {k : Type u} [Field k] [Algebra A k], 𝔮 ≤ RingHom.ker (algebraMap A k) →
    ∀ {F : Fin r → Submodule k (Fin (m + m) → k)}, IsLagrangianChain (algebraMap A k π) s c F →
      ∀ {S : Finset (Fin (m + m))}, (∀ l ∈ S, ∀ i, Pi.single l 1 ∈ F i) → S.card + n = m + m →
        HasLift π 𝔮 s c F

/-- The pivot step of the induction. -/
private theorem LiftsAll.hasLift_of_apply_ne_zero (hs : ∀ k, s k.rev = c - 1 - s k) {n : ℕ}
    (ih : LiftsAll π 𝔮 s c n) (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    (hF : IsLagrangianChain (algebraMap A k π) s c F) {S : Finset (Fin (m + m))}
    (hS : ∀ l ∈ S, ∀ i, Pi.single l 1 ∈ F i) (hn : S.card + (n + 1) = m + m)
    {j : Fin (m + m)} (hj : j ∉ S) {x : Fin (m + m) → k} (hx : x ∈ F (s j)) (hxj : x j ≠ 0) :
    HasLift π 𝔮 s c F :=
  .of_apply_ne_zero hs hF hS hj
    (fun h ↦ hxj (by simpa using hF.apply_rev_eq_zero (hS _ h) hx)) hx hxj
    fun _ hF' hS' ↦ ih h𝔮 hF' hS' (by rw [Finset.card_insert_of_notMem hj]; omega)

/-- Every family of dimension `m` over a field that satisfies the equations of the chain lifts. -/
private theorem liftsAll [𝔮.IsPrime] (hs : ∀ k, s k.rev = c - 1 - s k) (n : ℕ) :
    LiftsAll π 𝔮 s c n := by
  induction n with
  | zero =>
    intro k _ _ h𝔮 F hF S hS hn
    have hSu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).1 (by simpa using hn)
    refine hasLift_of_forall_eq_zero h𝔮 (S := S) (fun j hj hj' ↦ ?_) fun _ _ _ j hj ↦ ?_
    · simpa using hF.apply_rev_eq_zero (hS j hj) (hS j.rev hj' 0)
    · exact absurd (hSu ▸ Finset.mem_univ j) hj
  | succ n ih =>
    intro k _ _ h𝔮 F hF S hS hn
    by_cases h0 : ∀ i, ∀ x ∈ F i, ∀ j ∉ S, x j = 0
    · refine hasLift_of_forall_eq_zero h𝔮 (S := S) (fun j hj hj' ↦ ?_) h0
      simpa using hF.apply_rev_eq_zero (hS j hj) (hS j.rev hj' 0)
    -- take a nonzero free coordinate `x j` with the minimal number of steps from `i` to `s j`
    push Not at h0
    have hex : ∃ d, ∃ i, ∃ x ∈ F i, ∃ j ∉ S, x j ≠ 0 ∧ (s j - i).val = d := by
      obtain ⟨i, x, hx, j, hj, hxj⟩ := h0
      exact ⟨_, i, x, hx, j, hj, hxj, rfl⟩
    classical
    obtain ⟨i, x, hx, j, hj, hxj, hij⟩ := Nat.find_spec hex
    have hmin : ∀ i, ∀ x ∈ F i, ∀ j ∉ S, x j ≠ 0 → Nat.find hex ≤ (s j - i).val :=
      fun i x hx j hj hxj ↦ Nat.find_min' hex ⟨i, x, hx, j, hj, hxj, rfl⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hd | hd
    · obtain rfl : s j = i := sub_eq_zero.1 (Fin.ext (hij.trans hd))
      exact ih.hasLift_of_apply_ne_zero hs h𝔮 hF hS hn hj hx hxj
    obtain ⟨l, hl, hl', rfl⟩ := hF.exists_notMem hS hd hmin hx hj hxj hij
    have hxl : x l = 0 := by
      by_contra h
      have := hmin _ x hx l hl h
      rw [sub_self, Fin.val_zero] at this
      omega
    refine .of_deformation hF hS hj hl' hx hxj hxl
      (fun i x hx ↦ hF.single_mem hs hd hmin hj hl' hij i hx)
      (fun i x hx ↦ hF.single_mem hs hd hmin hl' (by rwa [Fin.rev_rev]) ?_ i hx)
      fun G hG hG' ⟨y, hy, hyl⟩ ↦
        ih.hasLift_of_apply_ne_zero hs (h𝔮.trans fun a ha ↦ ?_) hG hG' hn hl hy hyl
    · rw [← hij, hs, hs]
      congr 1
      abel
    · rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A k, RingHom.mem_ker.1 ha, map_zero]

end Chain

/-! ### Self-dual chains of lattices -/

section SelfDual

private theorem val_neg_eq_or {n : ℕ} (x : Fin n) :
    (x.val = 0 ∧ (-x).val = 0) ∨ (0 < x.val ∧ (-x).val + x.val = n) := by
  rw [Fin.val_neg']
  rcases Nat.eq_zero_or_pos x.val with h | h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The duality of a self-dual chain reverses the cyclic order of the lattices: there is an index
`c` such that `Λ_{a (c - i)}` represents the dual of `Λ_{a i}` for every `i`. -/
private theorem exists_forall_sub_eq_neg [NeZero r] {a : Fin r → Fin (m + m)} (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) : ∃ c : Fin r, ∀ i, a (c - i) = -a i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  -- a strictly increasing family is determined by its range, which is stable under negation
  have key {σ : Fin (n + 1) → Fin (n + 1)} (hσ : Function.Surjective σ)
      (h : StrictMono fun i ↦ -a (σ i)) : ∀ i, a i = -a (σ i) := by
    refine congr_fun ((ha.range_inj_of_wellFoundedLT h).1 (subset_antisymm ?_ ?_))
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hdual i
      obtain ⟨j, rfl⟩ := hσ j
      exact ⟨j, by simp [hj]⟩
    · rintro _ ⟨i, rfl⟩
      exact hdual (σ i)
  by_cases h0 : (a 0).val = 0
  · refine ⟨0, fun i ↦ ?_⟩
    rw [zero_sub, key (σ := Neg.neg) neg_surjective (fun i j hij ↦ ?_) (-i), neg_neg]
    have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hij |>.ne'
    have h1 : a 0 < a (-j) := ha (Fin.pos_iff_ne_zero.2 (neg_ne_zero.2 hj))
    have h3 := val_neg_eq_or (a (-i))
    have h4 := val_neg_eq_or (a (-j))
    rw [Fin.lt_def] at h1 ⊢
    beta_reduce
    by_cases hi : i = 0
    · rw [hi, neg_zero] at h3 ⊢
      omega
    · have h5 := val_neg_eq_or i
      have h6 := val_neg_eq_or j
      have h7 := Fin.val_ne_zero_iff.2 hi
      have h2 : a (-j) < a (-i) := ha (by rw [Fin.lt_def] at hij ⊢; omega)
      rw [Fin.lt_def] at h2
      omega
  · refine ⟨-1, fun i ↦ ?_⟩
    have hrev : -1 - i = i.rev := by rw [← Fin.neg_sub_one]; abel
    rw [hrev, key (σ := Fin.rev) Fin.rev_surjective (fun i j hij ↦ ?_) i.rev, Fin.rev_rev]
    have h1 := ha (Fin.rev_lt_rev.2 hij)
    have h2 : a 0 ≤ a j.rev := ha.monotone (Fin.zero_le _)
    have h3 := val_neg_eq_or (a i.rev)
    have h4 := val_neg_eq_or (a j.rev)
    rw [Fin.lt_def] at h1 ⊢
    rw [Fin.le_def] at h2
    beta_reduce
    omega

/-- The transitions of a self-dual chain that rescale `e_k` and `e_{2m-1-k}` are dual to each
other. -/
private theorem exists_step [NeZero r] {a : Fin r → Fin (m + m)} (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) : ∃ (s : Fin (m + m) → Fin r) (c : Fin r),
      (∀ i k, k ∈ standardChainStep a i ↔ i = s k) ∧ (∀ k, s k.rev = c - 1 - s k) ∧
        ∀ i, a (c - i) = -a i := by
  obtain ⟨c, hc⟩ := exists_forall_sub_eq_neg ha hdual
  choose s hs using existsUnique_mem_standardChainStep ha
  have hs' (i k) : k ∈ standardChainStep a i ↔ i = s k := ⟨(hs k).2 i, fun h ↦ h ▸ (hs k).1⟩
  refine ⟨s, c, hs', fun k ↦ ((hs' _ _).1 ?_).symm, hc⟩
  have h1 := (hs' _ _).2 (rfl : s k = s k)
  have h2 := val_neg_eq_or (a (s k))
  have h3 := val_neg_eq_or (a (s k + 1))
  rw [mem_standardChainStep_iff, finRotate_apply] at h1 ⊢
  rw [show c - 1 - s k + 1 = c - s k by abel, show c - 1 - s k = c - (s k + 1) by abel, hc, hc]
  simp only [Fin.lt_def, Fin.le_def, Fin.val_rev] at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

end SelfDual

/-! ### The lifting theorem -/

/-- **Lifting points of the symplectic incidence scheme.** Let `a` be the lattice indices of a
self-dual standard lattice chain and let `N` be a family of points of the Grassmannian of `k^(2m)`
over a field `k` over `A` that satisfies the equations of the symplectic incidence scheme of the
chain: the `i`th transition maps `N (i + 1)` into `N i`, and `N i` and `N j` are orthogonal if
`a j = -a i`. Let `𝔮` be a prime of `A` contained in the kernel of `A → k`. Then there are a local
domain `R` over `A`, in which the kernel of `A → R` is `𝔮`, a surjection `R → k` and a family `M`
over `R` that satisfies the same equations and reduces to `N`. -/
theorem exists_isLocalRing_lift_symplecticChain {A k : Type u} [CommRing A] [Field k]
    [Algebra A k] {π : A} {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    {a : Fin r → Fin (m + m)} (ha : StrictMono a) (hdual : ∀ i, ∃ j, a j = -a i)
    {N : Fin r → G(m, Fin (m + m) → k; k)}
    (hstep : ∀ i, ∀ x ∈ (N (finRotate r i)).toSubmodule,
      standardChainDiag (algebraMap A k π) a i * x ∈ (N i).toSubmodule)
    (horth : ∀ i j, a j = -a i → ∀ x ∈ (N i).toSubmodule, ∀ y ∈ (N j).toSubmodule,
      toBilin' (JAntidiag m k) x y = 0) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k) (M : Fin r → G(m, Fin (m + m) → R; R)), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧
      (∀ i, ∀ x ∈ (M (finRotate r i)).toSubmodule,
        standardChainDiag (algebraMap A R π) a i * x ∈ (M i).toSubmodule) ∧
      (∀ i j, a j = -a i → ∀ x ∈ (M i).toSubmodule, ∀ y ∈ (M j).toSubmodule,
        toBilin' (JAntidiag m R) x y = 0) ∧
      ∀ i, ∀ x ∈ (M i).toSubmodule, f ∘ x ∈ (N i).toSubmodule := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there are no equations, and any local domain with the given kernel works
    obtain ⟨R, _, _, _, _, f, hf, hker⟩ := Ideal.exists_isLocalRing_ker_algebraMap_eq h𝔮
    exact ⟨R, _, inferInstance, inferInstance, _, f, nofun, hf, hker, nofun, nofun, nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨s, c, hs, hsc, hc⟩ := exists_step ha hdual
  have hD {R : Type u} [CommRing R] (t : R) (i : Fin r) :
      standardChainDiag t a i = stepDiag t s i := by
    ext k
    by_cases h : i = s k
    · rw [standardChainDiag_of_mem _ ((hs i k).2 h), stepDiag, ite_eq_left h]
    · rw [standardChainDiag_of_notMem _ (mt (hs i k).1 h), stepDiag, ite_eq_right h]
  simp only [hD, finRotate_apply] at hstep ⊢
  have hN : IsLagrangianChain (algebraMap A k π) s c fun i ↦ (N i).toSubmodule :=
    ⟨⟨hstep, fun i ↦ horth i _ (hc i)⟩, fun i ↦ by rw [finrank_toSubmodule]; simp⟩
  obtain ⟨R, _, _, _, _, f, F, hf, hker, hF, hNF⟩ :=
    (liftsAll hsc (m + m) h𝔮 hN (S := ∅) (by simp) (by simp)).exists_isLocalRing
  have : IsLocalHom (f : R →+* k) := .of_surjective _ hf
  choose M hMF hMN using fun i ↦
    exists_toSubmodule_le_of_isLocalHom (f : R →+* k) (N i) (hNF i)
  -- `F i` is contained in the orthogonal of `M (c - i)`, which is `M i`
  have hrank (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) (Fin (m + m) → R) p = m + m :=
    Module.rankAtStalk_fin_fun _ _
  obtain rfl : F = fun i ↦ (M i).toSubmodule := funext fun i ↦ by
    refine le_antisymm (fun x hx ↦ ?_) (hMF i)
    rw [(eq_orthogonal_iff hrank (toBilin' (JAntidiag m R)) (M (c - i)) (M i)).2
      fun x hx y hy ↦ hF.eq_zero _ x (hMF _ hx) y (by simpa using hMF i hy),
      toSubmodule_orthogonal]
    exact fun y hy ↦ hF.eq_zero _ y (hMF _ hy) x (by simpa using hx)
  refine ⟨R, _, inferInstance, inferInstance, _, f, M, hf, hker, hF.stepDiag_mul_mem,
    fun i j hij ↦ ?_, hMN⟩
  obtain rfl : j = c - i := ha.injective (hij.trans (hc i).symm)
  exact hF.eq_zero i

end TauCeti.AlgebraicGeometry
