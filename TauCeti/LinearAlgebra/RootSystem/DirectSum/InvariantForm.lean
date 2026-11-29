/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import TauCeti.LinearAlgebra.RootSystem.DirectSum.Internal
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.HomInvariance.RootForm

/-!
# Canonical bilinear forms and anisotropy of direct sums of root pairings

For a finite family of finite root pairings `P : ∀ c, RootPairing (ι c) R (M c) (N c)`, the
canonical bilinear form `RootForm` and coroot form `CorootForm` of the external direct sum
`RootPairing.pi P` and internal direct sum `RootPairing.internalDirectSum hEi hEt P` decompose as
orthogonal sums of the summands' canonical forms. In particular, both external and internal direct
sums preserve and reflect anisotropy (`IsAnisotropic`).

## Main results

* `RootPairing.pi_polarization_apply`: coordinate formula for the polarization of
  `RootPairing.pi P`.
* `RootPairing.pi_rootForm_apply_apply` and `RootPairing.pi_corootForm_apply_apply`: orthogonal
  sum decompositions for the canonical forms of `RootPairing.pi P`.
* `RootPairing.pi_rootForm_single_left`, `RootPairing.pi_rootForm_single_right`,
  `RootPairing.pi_corootForm_single_left`, and `RootPairing.pi_corootForm_single_right`:
  single-coordinate `@[simp]` reductions of the canonical forms of `RootPairing.pi P`.
* `RootPairing.isAnisotropic_pi` and `RootPairing.isAnisotropic_pi_iff`: anisotropy of finite
  external direct sums.
* `RootPairing.internalDirectSum_rootForm_apply_apply` and
  `RootPairing.internalDirectSum_corootForm_apply_apply`: orthogonal sum decompositions for the
  canonical forms of `RootPairing.internalDirectSum hEi hEt P`.
* `RootPairing.internalDirectSum_rootForm_coe_left`,
  `RootPairing.internalDirectSum_rootForm_coe_right`,
  `RootPairing.internalDirectSum_corootForm_comp_internalProjection_left`, and
  `RootPairing.internalDirectSum_corootForm_comp_internalProjection_right`: single-summand
  `@[simp]` reductions of the canonical forms of `RootPairing.internalDirectSum hEi hEt P`.
* `RootPairing.isAnisotropic_internalDirectSum` and
  `RootPairing.isAnisotropic_internalDirectSum_iff`: anisotropy of finite internal direct sums.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2.
-/

public section

open TauCeti

namespace RootPairing

section External

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*}
  [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
  [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  (P : ∀ c, RootPairing (ι c) R (M c) (N c)) [∀ c, Fintype (ι c)]

/-- The polarization of `RootPairing.pi P` acts coordinatewise as `(P c).Polarization`. -/
@[simp]
theorem pi_polarization_apply (x : ∀ c, M c) (c : κ) :
    (pi P).Polarization x c = (P c).Polarization (x c) := by
  rw [Polarization_apply, Fintype.sum_sigma]
  simp only [pi_coroot, pi_coroot'_apply, ← Pi.single_smul]
  simp_rw [← LinearMap.single_apply (R := R) (φ := N), ← map_sum, LinearMap.single_apply]
  simp [Polarization_apply]

/-- **The canonical bilinear form of a finite direct sum is the orthogonal sum of the summands'
canonical forms.**

Not a `simp` lemma: `RootPairing.pi_rootForm_single_left` and `RootPairing.pi_rootForm_single_right`
are the `@[simp]` normal forms on single-coordinate inputs. -/
theorem pi_rootForm_apply_apply (x y : ∀ c, M c) :
    (pi P).RootForm x y = ∑ c, (P c).RootForm (x c) (y c) := by
  simp only [rootForm_apply_apply, Fintype.sum_sigma, pi_coroot'_apply]

/-- **The canonical coroot bilinear form of a finite direct sum is the orthogonal sum of the
summands' coroot forms.**

Not a `simp` lemma: `RootPairing.pi_corootForm_single_left` and
`RootPairing.pi_corootForm_single_right` are the `@[simp]` normal forms on single-coordinate
inputs. -/
theorem pi_corootForm_apply_apply (x y : ∀ c, N c) :
    (pi P).CorootForm x y = ∑ c, (P c).CorootForm (x c) (y c) := by
  dsimp only [CorootForm]
  rw [pi_flip, pi_rootForm_apply_apply]

/-- Evaluating the canonical root form of `RootPairing.pi P` with a single-coordinate vector on the
left reduces to `(P c).RootForm` against the `c`-th coordinate of the second argument. -/
@[simp]
theorem pi_rootForm_single_left (c : κ) (x : M c) (y : ∀ d, M d) :
    (pi P).RootForm (Pi.single c x) y = (P c).RootForm x (y c) := by
  rw [pi_rootForm_apply_apply, Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    simp [Pi.single_eq_of_ne hdc]
  · simp

private theorem rootForm_comm {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Fintype ι] (x y : M) :
    P.RootForm x y = P.RootForm y x := by
  rw [← P.rootForm_symmetric.eq, RingHom.id_apply]

private theorem corootForm_comm {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Fintype ι] (x y : N) :
    P.CorootForm x y = P.CorootForm y x := by
  rw [CorootForm, rootForm_comm, ← CorootForm]

/-- Evaluating the canonical root form of `RootPairing.pi P` with a single-coordinate vector on the
right reduces to `(P c).RootForm` against the `c`-th coordinate of the first argument. -/
@[simp]
theorem pi_rootForm_single_right (x : ∀ d, M d) (c : κ) (y : M c) :
    (pi P).RootForm x (Pi.single c y) = (P c).RootForm (x c) y := by
  rw [rootForm_comm, pi_rootForm_single_left, rootForm_comm]

/-- Evaluating the canonical coroot form of `RootPairing.pi P` with a single-coordinate coweight on
the left reduces to `(P c).CorootForm` against the `c`-th coordinate of the second argument. -/
@[simp]
theorem pi_corootForm_single_left (c : κ) (x : N c) (y : ∀ d, N d) :
    (pi P).CorootForm (Pi.single c x) y = (P c).CorootForm x (y c) := by
  dsimp only [CorootForm]
  rw [pi_flip, pi_rootForm_single_left]

/-- Evaluating the canonical coroot form of `RootPairing.pi P` with a single-coordinate coweight on
the right reduces to `(P c).CorootForm` against the `c`-th coordinate of the first argument. -/
@[simp]
theorem pi_corootForm_single_right (x : ∀ d, N d) (c : κ) (y : N c) :
    (pi P).CorootForm x (Pi.single c y) = (P c).CorootForm (x c) y := by
  rw [corootForm_comm, pi_corootForm_single_left, corootForm_comm]

/-- A finite direct sum of anisotropic finite root pairings is anisotropic. -/
instance isAnisotropic_pi [∀ c, (P c).IsAnisotropic] : (pi P).IsAnisotropic where
  rootForm_root_ne_zero := by
    rintro ⟨c, i⟩
    simp [IsAnisotropic.rootForm_root_ne_zero (P := P c) i]
  corootForm_coroot_ne_zero := by
    rintro ⟨c, i⟩
    simp [IsAnisotropic.corootForm_coroot_ne_zero (P := P c) i]

/-- **A finite direct sum of finite root pairings is anisotropic iff every summand is
anisotropic.** -/
theorem isAnisotropic_pi_iff : (pi P).IsAnisotropic ↔ ∀ c, (P c).IsAnisotropic := by
  refine ⟨fun _ c ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun _ ↦ isAnisotropic_pi P⟩
  · simpa using IsAnisotropic.rootForm_root_ne_zero (P := pi P) ⟨c, i⟩
  · simpa using IsAnisotropic.corootForm_coroot_ne_zero (P := pi P) ⟨c, i⟩

end External

section Internal

variable {κ R M : Type*} [Fintype κ] [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M]
  {E : κ → Submodule R M} (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  (P : ∀ c, RootPairing (ι c) R (E c) (N c)) [∀ c, Fintype (ι c)]

/-- **The canonical bilinear form of an internal direct sum is the orthogonal sum of the summands'
canonical forms along `TauCeti.internalProjection`.**

Not a `simp` lemma: `RootPairing.internalDirectSum_rootForm_coe_left` and
`RootPairing.internalDirectSum_rootForm_coe_right` are the `@[simp]` normal forms on summand
inclusions. -/
theorem internalDirectSum_rootForm_apply_apply (x y : M) :
    (internalDirectSum hEi hEt P).RootForm x y =
      ∑ c, (P c).RootForm (internalProjection hEi hEt c x) (internalProjection hEi hEt c y) := by
  let _ : DecidableEq κ := Classical.decEq κ
  rw [← (piEquivInternalDirectSum hEi hEt P).symm.toHom.rootForm_weightMap,
    pi_rootForm_apply_apply]
  simp [Equiv.inv_weightMap]

/-- **The canonical coroot bilinear form of an internal direct sum is the orthogonal sum of the
summands' coroot forms on the summand restrictions of dual functionals.**

Not a `simp` lemma: `RootPairing.internalDirectSum_corootForm_comp_internalProjection_left` and
`RootPairing.internalDirectSum_corootForm_comp_internalProjection_right` are the `@[simp]` normal
forms on functionals extended from a single summand. -/
theorem internalDirectSum_corootForm_apply_apply (f g : Module.Dual R M) :
    (internalDirectSum hEi hEt P).CorootForm f g =
      ∑ c, (P c).CorootForm
        ((P c).flip.toPerfPair.symm (f.comp (E c).subtype))
        ((P c).flip.toPerfPair.symm (g.comp (E c).subtype)) := by
  let _ : DecidableEq κ := Classical.decEq κ
  rw [← (piEquivInternalDirectSum hEi hEt P).toHom.corootForm_coweightMap,
    pi_corootForm_apply_apply]
  simp

/-- Evaluating the canonical root form of `internalDirectSum` with a summand vector `(x : M)` on
the left reduces to `(P c).RootForm` against `internalProjection hEi hEt c y`. -/
@[simp]
theorem internalDirectSum_rootForm_coe_left (c : κ) (x : E c) (y : M) :
    (internalDirectSum hEi hEt P).RootForm (x : M) y =
      (P c).RootForm x (internalProjection hEi hEt c y) := by
  let _ : DecidableEq κ := Classical.decEq κ
  rw [internalDirectSum_rootForm_apply_apply, Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    simp [internalProjection_apply_of_ne hEi hEt hdc.symm]
  · simp

/-- Evaluating the canonical root form of `internalDirectSum` with a summand vector `(y : M)` on
the right reduces to `(P c).RootForm` against `internalProjection hEi hEt c x`. -/
@[simp]
theorem internalDirectSum_rootForm_coe_right (x : M) (c : κ) (y : E c) :
    (internalDirectSum hEi hEt P).RootForm x (y : M) =
      (P c).RootForm (internalProjection hEi hEt c x) y := by
  rw [rootForm_comm, internalDirectSum_rootForm_coe_left, rootForm_comm]

/-- Evaluating the canonical coroot form of `internalDirectSum` with a functional extended from
summand `c` on the left reduces to `(P c).CorootForm` against the restriction of `f` to `E c`. -/
@[simp]
theorem internalDirectSum_corootForm_comp_internalProjection_left
    (c : κ) (g : Module.Dual R (E c)) (f : Module.Dual R M) :
    (internalDirectSum hEi hEt P).CorootForm (g.comp (internalProjection hEi hEt c)) f =
      (P c).CorootForm ((P c).flip.toPerfPair.symm g)
        ((P c).flip.toPerfPair.symm (f.comp (E c).subtype)) := by
  let _ : DecidableEq κ := Classical.decEq κ
  rw [internalDirectSum_corootForm_apply_apply, Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    simp [hdc]
  · simp

/-- Evaluating the canonical coroot form of `internalDirectSum` with a functional extended from
summand `c` on the right reduces to `(P c).CorootForm` against the restriction of `f` to `E c`. -/
@[simp]
theorem internalDirectSum_corootForm_comp_internalProjection_right
    (f : Module.Dual R M) (c : κ) (g : Module.Dual R (E c)) :
    (internalDirectSum hEi hEt P).CorootForm f (g.comp (internalProjection hEi hEt c)) =
      (P c).CorootForm ((P c).flip.toPerfPair.symm (f.comp (E c).subtype))
        ((P c).flip.toPerfPair.symm g) := by
  rw [corootForm_comm, internalDirectSum_corootForm_comp_internalProjection_left, corootForm_comm]

end Internal

section InternalAnisotropic

variable {κ R M : Type*} [Finite κ] [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M]
  {E : κ → Submodule R M} (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  (P : ∀ c, RootPairing (ι c) R (E c) (N c)) [∀ c, Fintype (ι c)] [Fintype (Σ c, ι c)]

/-- **A finite internal direct sum of finite root pairings is anisotropic iff every summand is
anisotropic.** -/
theorem isAnisotropic_internalDirectSum_iff :
    (internalDirectSum hEi hEt P).IsAnisotropic ↔ ∀ c, (P c).IsAnisotropic := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  obtain rfl : ‹Fintype (Σ c, ι c)› = Sigma.instFintype := Subsingleton.elim _ _
  exact (Equiv.isAnisotropic_iff (piEquivInternalDirectSum hEi hEt P)).symm.trans
    (isAnisotropic_pi_iff P)

/-- A finite internal direct sum of anisotropic finite root pairings is anisotropic. -/
instance isAnisotropic_internalDirectSum [∀ c, (P c).IsAnisotropic] :
    (internalDirectSum hEi hEt P).IsAnisotropic :=
  (isAnisotropic_internalDirectSum_iff hEi hEt P).mpr ‹_›

end InternalAnisotropic

end RootPairing
