/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Triangular
public import TauCeti.Algebra.Lie.Subalgebra.Complement
public import TauCeti.Algebra.Lie.Subalgebra.Character
import TauCeti.Algebra.Lie.Subalgebra.LieSpan

/-!
# The positive Borel subalgebra of a Kac–Moody presentation

The Cartan subalgebra normalizes the positive subalgebra, so their vector-space sum is a
Lie subalgebra `𝔟⁺ = 𝔥 + n⁺`. The triangular decomposition makes `n⁻` a complement of `𝔟⁺`,
and makes `𝔥` and `n⁺` complementary inside `𝔟⁺`. These are the two decompositions used by
PBW to factor the enveloping algebra and construct induced highest-weight modules.

Since `⁅𝔟⁺, 𝔟⁺⁆ ⊆ n⁺`, every functional `λ` on the Cartan space `H` gives a character
`TauCeti.KacMoody.borelCharacter` of `𝔟⁺`, `cartanElement R x + n ↦ λ(x)` for `x ∈ H` and
`n ∈ n⁺`, whenever `λ` vanishes on the kernel of `H → 𝔥`; the kernel condition makes the value
independent of the chosen preimage `x`. The kernel condition holds for every weight for a
generalized Cartan matrix, by `TauCeti.KacMoody.cartanElement_injective`. This is the character of
the one-dimensional `𝔟⁺`-module from which the Verma module of highest weight `λ` is induced.

The Borel subalgebra construction works over every field and for every integer matrix admitting
a realization; it needs neither a finite-dimensional algebra nor a nonsingular Cartan matrix.

The sum construction follows the finite-type Borel construction in
`TauCeti.Algebra.Lie.Weights.Borel`, using the generator relations in place of finite root theory.
The derived-bracket lemma and character construction, including their Cartan and positive
evaluations, follow `TauCeti.borelCharacter` and its supporting derived-bracket lemma there.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.3 and §9.1.
-/

public section

namespace TauCeti.KacMoody

open LieSubalgebra

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

/-- The Cartan subalgebra preserves the positive subalgebra under the adjoint action. -/
theorem lie_mem_positiveSubalgebra_of_mem_cartanSubalgebra
    {x y : PresentedLieAlgebra R} (hx : x ∈ cartanSubalgebra R)
    (hy : y ∈ positiveSubalgebra R) : ⁅x, y⁆ ∈ positiveSubalgebra R := by
  obtain ⟨h, rfl⟩ := (mem_cartanSubalgebra_iff R).1 hx
  rw [positiveSubalgebra_def] at hy ⊢
  refine lie_mem_of_mem_lieSpan ?_ hy
  rintro _ ⟨i, rfl⟩
  rw [lie_cartanElement_positiveGenerator]
  exact Submodule.smul_mem _ _ (subset_lieSpan ⟨i, rfl⟩)

/-- The positive Borel subalgebra `𝔟⁺ = 𝔥 + n⁺` of the full presentation. -/
noncomputable def borelSubalgebra : LieSubalgebra K (PresentedLieAlgebra R) where
  __ := (cartanSubalgebra R).toSubmodule ⊔ (positiveSubalgebra R).toSubmodule
  lie_mem' hx hy := Submodule.mem_sup_right
    ((positiveSubalgebra R).lie_mem_of_mem_sup_of_mem_sup (cartanSubalgebra R).toSubmodule
      (fun _ hx _ hy ↦ LieSubalgebra.lie_eq_zero_of_mem hx hy)
      (fun _ hx _ hy ↦ lie_mem_positiveSubalgebra_of_mem_cartanSubalgebra R hx hy) hx hy)

/-- The Borel subalgebra is the vector-space sum of its Cartan and positive parts. -/
@[simp]
theorem borelSubalgebra_toSubmodule :
    (borelSubalgebra R).toSubmodule =
      (cartanSubalgebra R).toSubmodule ⊔ (positiveSubalgebra R).toSubmodule := (rfl)

/-- An element of the Borel subalgebra is a sum of a Cartan element and a positive element. -/
theorem mem_borelSubalgebra_iff {z : PresentedLieAlgebra R} :
    z ∈ borelSubalgebra R ↔ ∃ h ∈ cartanSubalgebra R,
      ∃ p ∈ positiveSubalgebra R, h + p = z :=
  Submodule.mem_sup

/-- The Cartan subalgebra lies in the positive Borel subalgebra. -/
theorem cartanSubalgebra_le_borelSubalgebra : cartanSubalgebra R ≤ borelSubalgebra R :=
  fun _ hx => Submodule.mem_sup_left hx

/-- The positive subalgebra lies in the positive Borel subalgebra. -/
theorem positiveSubalgebra_le_borelSubalgebra : positiveSubalgebra R ≤ borelSubalgebra R :=
  fun _ hx => Submodule.mem_sup_right hx

/-- The Borel subalgebra is also the join in the lattice of Lie subalgebras. -/
theorem borelSubalgebra_eq_sup :
    borelSubalgebra R = cartanSubalgebra R ⊔ positiveSubalgebra R := by
  refine le_antisymm ?_ (sup_le (cartanSubalgebra_le_borelSubalgebra R)
    (positiveSubalgebra_le_borelSubalgebra R))
  intro z hz
  obtain ⟨h, hh, p, hp, rfl⟩ := (mem_borelSubalgebra_iff R).1 hz
  exact add_mem (le_sup_left (a := cartanSubalgebra R) hh)
    (le_sup_right (b := positiveSubalgebra R) hp)

/-- The positive subalgebra is stable under the adjoint action of the Borel subalgebra. -/
theorem lie_mem_positiveSubalgebra_of_mem_borelSubalgebra
    {x y : PresentedLieAlgebra R} (hx : x ∈ borelSubalgebra R)
    (hy : y ∈ positiveSubalgebra R) : ⁅x, y⁆ ∈ positiveSubalgebra R := by
  obtain ⟨h, hh, p, hp, rfl⟩ := (mem_borelSubalgebra_iff R).1 hx
  rw [add_lie]
  exact add_mem (lie_mem_positiveSubalgebra_of_mem_cartanSubalgebra R hh hy)
    ((positiveSubalgebra R).lie_mem hp hy)

/-- The negative subalgebra and the positive Borel subalgebra are complementary as subspaces. -/
theorem isCompl_negativeSubalgebra_borelSubalgebra :
    IsCompl (negativeSubalgebra R).toSubmodule (borelSubalgebra R).toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [borelSubalgebra_toSubmodule]
    exact disjoint_negativeSubalgebra_cartanSubalgebra_sup_positiveSubalgebra R
  · rw [codisjoint_iff, borelSubalgebra_toSubmodule, ← sup_assoc]
    exact negativeSubalgebra_sup_cartanSubalgebra_sup_positiveSubalgebra_eq_top R

/-- Inside the Borel subalgebra, the Cartan and positive subalgebras are complementary. -/
theorem isCompl_cartanSubalgebra_positiveSubalgebra_ofLe :
    IsCompl
      ((cartanSubalgebra R).ofLe (cartanSubalgebra_le_borelSubalgebra R)).toSubmodule
      ((positiveSubalgebra R).ofLe (positiveSubalgebra_le_borelSubalgebra R)).toSubmodule :=
  LieSubalgebra.isCompl_ofLe (cartanSubalgebra_le_borelSubalgebra R)
    (positiveSubalgebra_le_borelSubalgebra R)
    (disjoint_positiveSubalgebra_cartanSubalgebra R).symm
    (borelSubalgebra_toSubmodule R).symm

/-- Every Cartan element lies in the positive Borel subalgebra. -/
@[simp]
theorem cartanElement_mem_borelSubalgebra (x : H) : cartanElement R x ∈ borelSubalgebra R :=
  cartanSubalgebra_le_borelSubalgebra R (cartanElement_mem_cartanSubalgebra R x)

/-- Every raising generator lies in the positive Borel subalgebra. -/
@[simp]
theorem positiveGenerator_mem_borelSubalgebra (i : I) :
    positiveGenerator R i ∈ borelSubalgebra R :=
  positiveSubalgebra_le_borelSubalgebra R (positiveGenerator_mem_positiveSubalgebra R i)

/-- The bracket of two elements of the positive Borel subalgebra lies in `n⁺`. -/
theorem lie_mem_positiveSubalgebra_of_mem_borelSubalgebra_of_mem_borelSubalgebra
    {x y : PresentedLieAlgebra R} (hx : x ∈ borelSubalgebra R) (hy : y ∈ borelSubalgebra R) :
    ⁅x, y⁆ ∈ positiveSubalgebra R := by
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule] at hx hy
  exact (positiveSubalgebra R).lie_mem_of_mem_sup_of_mem_sup (cartanSubalgebra R).toSubmodule
    (fun _ hx _ hy ↦ LieSubalgebra.lie_eq_zero_of_mem hx hy)
    (fun _ hx _ hy ↦ lie_mem_positiveSubalgebra_of_mem_cartanSubalgebra R hx hy) hx hy

/-! ### The Borel character of a weight -/

section BorelCharacter

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R} (lam : Module.Dual K H)
  (hker : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)

/-- The character `cartanElement R x + n ↦ λ(x)` of the positive Borel subalgebra, for `x ∈ H`,
`n ∈ n⁺` and a weight `λ` vanishing on the kernel of the Cartan map; the kernel condition makes the
value independent of the chosen preimage `x`. It evaluates `λ` on Cartan elements and vanishes on
the positive subalgebra. -/
noncomputable def borelCharacter : LieAlgebra.LieCharacter K (borelSubalgebra R) :=
  (borelSubalgebra R).restrictCharacter
    ((cartanElement R).rangeRestrict.liftOfSurjective (cartanElement R).surjective_rangeRestrict
        ⟨lam, by simpa only [LinearMap.ker_rangeRestrict] using hker⟩ ∘ₗ
      (LinearEquiv.ofEq _ _ (cartanSubalgebra_toSubmodule R)).toLinearMap ∘ₗ
        (LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _) ∘ₗ (triangularEquiv R).symm.toLinearMap)
    (by
      intro x hx y hy
      have h := lie_mem_positiveSubalgebra_of_mem_borelSubalgebra_of_mem_borelSubalgebra R hx hy
      simp [triangularEquiv_symm_coe_positive R ⟨_, h⟩])

/-- The Borel character evaluates the descended weight on the Cartan component. -/
theorem borelCharacter_apply (x : borelSubalgebra R) :
    borelCharacter lam hker x =
      (cartanElement R).rangeRestrict.liftOfSurjective (cartanElement R).surjective_rangeRestrict
        ⟨lam, by simpa only [LinearMap.ker_rangeRestrict] using hker⟩
        (LinearEquiv.ofEq _ _ (cartanSubalgebra_toSubmodule R)
          ((triangularEquiv R).symm x).snd.fst) := by
  simp only [borelCharacter, LieSubalgebra.restrictCharacter_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.fst_apply, LinearMap.snd_apply]

/-- The Borel character takes the value `λ(x)` on the Cartan element of `x`. -/
@[simp]
theorem borelCharacter_apply_cartanElement (x : H) :
    borelCharacter lam hker ⟨cartanElement R x, cartanElement_mem_borelSubalgebra R x⟩ = lam x := by
  rw [borelCharacter_apply]
  simp only [triangularEquiv_symm_cartanElement]
  have he : LinearEquiv.ofEq _ _ (cartanSubalgebra_toSubmodule R)
      (⟨cartanElement R x, cartanElement_mem_cartanSubalgebra R x⟩ : cartanSubalgebra R) =
        (cartanElement R).rangeRestrict x := by
    apply Subtype.ext
    simp
  rw [he, LinearMap.equivOfSurjective_apply]

/-- The Borel character vanishes on the positive subalgebra. -/
@[simp]
theorem borelCharacter_apply_of_mem_positiveSubalgebra {x : borelSubalgebra R}
    (hx : (x : PresentedLieAlgebra R) ∈ positiveSubalgebra R) : borelCharacter lam hker x = 0 := by
  simp [borelCharacter_apply, triangularEquiv_symm_coe_positive R ⟨_, hx⟩]

/-- **The Borel character of `h + n`** is `λ(x)`, for the Cartan element `h` of `x ∈ H` and `n` in
the positive subalgebra. -/
@[simp]
theorem borelCharacter_apply_cartanElement_add {x : H} {n : PresentedLieAlgebra R}
    (hn : n ∈ positiveSubalgebra R) :
    borelCharacter lam hker ⟨cartanElement R x + n, add_mem (cartanElement_mem_borelSubalgebra R x)
      (positiveSubalgebra_le_borelSubalgebra R hn)⟩ = lam x := by
  have hsplit : (⟨cartanElement R x + n, add_mem (cartanElement_mem_borelSubalgebra R x)
      (positiveSubalgebra_le_borelSubalgebra R hn)⟩ : borelSubalgebra R) =
      ⟨cartanElement R x, cartanElement_mem_borelSubalgebra R x⟩ +
        ⟨n, positiveSubalgebra_le_borelSubalgebra R hn⟩ := by
    apply Subtype.ext
    simp
  rw [hsplit, map_add, borelCharacter_apply_cartanElement,
    borelCharacter_apply_of_mem_positiveSubalgebra lam hker hn, add_zero]

end BorelCharacter

end TauCeti.KacMoody
