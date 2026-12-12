/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Hecke.Charpoly
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Unramified.Field
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The Hecke algebra of a Galois-stable set of characters over a subfield of `ℂ`

Let `F` be a subfield of `ℂ` and `s` a set of characters modulo `N`. The Hecke operators `Tₙ` at
every positive index `n` act on the new parts `S_k(N, ψ)ⁿᵉʷ` of `S_k(N, ψ)` for `ψ ∈ s`, hence on
their product. This file studies the algebra they generate over `F` inside the product of the
complex endomorphism algebras of the `S_k(N, ψ)ⁿᵉʷ`; equivalently, the algebra generated over `F`
by the `Tₙ` acting blockwise on `⨁_{ψ ∈ s} S_k(N, ψ)ⁿᵉʷ`. The two descents of the Hecke algebra
are special cases: over `ℚ` for a whole Galois orbit of characters (`F = ⊥`), and over the
character field `ℚ(χ)` for a single character (`F = ℚ(χ)`, `s = {χ}`), where evaluation at `χ`
identifies the algebra with the one the `Tₙ` generate over `ℚ(χ)` inside the endomorphisms of
`S_k(N, χ)ⁿᵉʷ`.

Each newform `f` with nebentypus in `s` is a joint eigenvector in the component of its
nebentypus, so it defines an `F`-algebra character of the algebra sending `Tₙ` to the Fourier
coefficient `aₙ(f)`. Since the newforms of nebentypus `ψ` form a basis of `S_k(N, ψ)ⁿᵉʷ`, an
element of the algebra is determined by its values at these characters, and distinct newforms give
distinct characters. The character of `f` maps the algebra onto the field `F(aₙ(f) : n)`, which is
finite over `F` since the coefficient field `K_f` is a number field. Hence the algebra is
commutative and reduced, and it embeds into the product of these fields; so it is finite étale
over `F`.

Every `F`-algebra character of the algebra is the character of a newform `f` followed by an
`F`-embedding `σ` of `F(aₙ(f) : n)` into `ℂ`: the kernels of the newform characters have zero
intersection, so the prime kernel of a character contains one of them. The embedding `σ` extends
to an automorphism `τ` of `ℂ` fixing `F`, and the Galois conjugate of `f` by `τ` is a newform with
nebentypus `τ ∘ χ_f` and Fourier coefficients `σ(aₙ(f))`
(`HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`). So when `s` contains `τ ∘ χ_f` for
every such `τ` and every newform `f` with nebentypus in `s` (`TauCeti.IsNebentypusGaloisStable`),
for instance when `s` is stable under the automorphisms of `ℂ` fixing `F`, or when `s = {χ}` and
`F = ℚ(χ)`, the characters of the algebra, before or after `⊗_F ℂ`, are exactly the characters of
the newforms with nebentypus in `s`, and base change to `ℂ` recovers the complex algebra generated
by the `Tₙ`; for a single character, the complex Hecke algebra of `S_k(N, χ)ⁿᵉʷ`. Over `ℚ` a
single character need not be stable: complex conjugation sends a newform of a nebentypus `χ` with
`χ(u) = i` to one of nebentypus `χ⁻¹ ≠ χ`.

## Main definitions

* `TauCeti.heckeTCuspNewPiEnd k s n`: the Hecke operator `Tₙ` on the new parts of the characters
  in `s`.
* `TauCeti.heckeTCuspNewPiAlgebra k s` and `TauCeti.heckeTCuspNewPiSubfieldAlgebra F k s`: the
  algebras the `Tₙ` generate over `ℂ` and over `F`.
* `TauCeti.heckeTCuspNewCharSubfieldAlgebra F k χ`: the algebra the `Tₙ` generate over `F` inside
  the endomorphisms of `S_k(N, χ)ⁿᵉʷ`.
* `TauCeti.IsNebentypusGaloisStable F k s`: `s` contains `τ ∘ χ_f` for every newform `f` with
  nebentypus `χ_f ∈ s` and every automorphism `τ` of `ℂ` fixing `F`.
* `TauCeti.heckeTCuspNewPiSubfieldCharacter F f`: the character of a newform `f` with nebentypus
  in `s`, and `TauCeti.heckeTCuspNewPiSubfieldCoefficientCharacter F f` the same character valued
  in `F(aₙ(f) : n)`.
* `TauCeti.heckeTCuspNewPiSubfieldCharacterEquiv F k s hs` and
  `TauCeti.heckeTCuspNewPiSubfieldCharacterEquivBaseChange F k s hs`: when `s` is stable in this
  sense, the bijections between the newforms with nebentypus in `s` and the characters of the
  algebra over `F`, before and after `⊗_F ℂ`.
* `TauCeti.heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv F k s hs`: for such `s`, the isomorphism
  from the base change of the algebra over `F` to `ℂ` onto the complex algebra.
* `TauCeti.heckeTCuspNewPiAlgebraSingletonEquiv k χ` and
  `TauCeti.heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ`: for `s = {χ}`, evaluation at `χ`
  identifies the algebras over `ℂ` and over `F` with those of `S_k(N, χ)ⁿᵉʷ`.
* `TauCeti.heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv F k χ hχ`: the base change isomorphism
  for a single character, onto the complex Hecke algebra `TauCeti.heckeTCuspNewCharAlgebra k χ`.

## Main results

* `TauCeti.heckeTCuspNewPiSubfieldCharacter_injective`: distinct newforms give distinct
  characters.
* `TauCeti.heckeTCuspNewPiSubfieldAlgebra_finite`,
  `TauCeti.isSemisimpleRing_heckeTCuspNewPiSubfieldAlgebra`,
  `TauCeti.heckeTCuspNewPiSubfieldAlgebra_etale`: the algebra over `F` is finite-dimensional,
  semisimple and étale.
* `TauCeti.range_heckeTCuspNewPiSubfieldCharacter`: the character of a newform `f` maps the
  algebra onto `F(aₙ(f) : n)`.
* `TauCeti.exists_algHom_comp_heckeTCuspNewPiSubfieldCoefficientCharacter_eq`: every
  `F`-algebra character of the algebra is the character of a newform followed by an `F`-embedding
  of `F(aₙ(f) : n)`.
* `TauCeti.exists_heckeTCuspNewPiSubfieldCharacter_eq_comp`: such a composite is the character of
  a newform with nebentypus in `s` when `s` contains the conjugates `τ ∘ χ_f`.
* `TauCeti.heckeTCuspNewPiSubfieldCharacter_bijective`: when `s` contains these conjugates for
  every `f`, the characters of the algebra are exactly the characters of the newforms with
  nebentypus in `s`.
* `TauCeti.isNebentypusGaloisStable_of_forall_mem` and
  `TauCeti.isNebentypusGaloisStable_CharacterField_singleton`: the stability holds when `s` is
  stable under the automorphisms of `ℂ` fixing `F`, and for `s = {χ}` over `ℚ(χ)`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Chapter 3, for the Hecke algebra and its eigenvalue characters.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  §6.5, for the coefficient fields of newforms and the Galois conjugates of newforms.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 HeckeRing.GL2.Newform
  Matrix.SpecialLinearGroup
open scoped MatrixGroups TensorProduct

namespace TauCeti

variable (F : IntermediateField ℚ ℂ) {N : ℕ} [NeZero N] (k : ℤ) (s : Set ((ZMod N)ˣ →* ℂˣ))

/-- The Hecke operator `Tₙ` on the new parts `S_k(N, ψ)ⁿᵉʷ` of the characters `ψ ∈ s`, acting on
each of them. -/
def heckeTCuspNewPiEnd (n : ℕ+) :
    ∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype) :=
  fun ψ ↦ heckeTCuspNewCharEnd k ψ.val n

/-- The component of `heckeTCuspNewPiEnd k s n` at `ψ ∈ s` is `Tₙ` on `S_k(N, ψ)ⁿᵉʷ`. -/
@[simp]
theorem heckeTCuspNewPiEnd_apply (n : ℕ+) (ψ : s) :
    heckeTCuspNewPiEnd k s n ψ = heckeTCuspNewCharEnd k ψ.val n :=
  (rfl)

/-- The complex Hecke algebra of the new parts `S_k(N, ψ)ⁿᵉʷ` of the characters `ψ ∈ s`: the
`ℂ`-subalgebra of the product of their complex endomorphism algebras generated by the `Tₙ`. -/
def heckeTCuspNewPiAlgebra :
    Subalgebra ℂ
      (∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) :=
  Algebra.adjoin ℂ (Set.range (heckeTCuspNewPiEnd k s))

/-- The defining generators of the complex Hecke algebra of the new parts of the characters in
`s`. -/
theorem heckeTCuspNewPiAlgebra_def :
    heckeTCuspNewPiAlgebra k s = Algebra.adjoin ℂ (Set.range (heckeTCuspNewPiEnd k s)) :=
  (rfl)

/-- Each `Tₙ` lies in the complex Hecke algebra of the new parts of the characters in `s`. -/
@[simp]
theorem heckeTCuspNewPiEnd_mem_heckeTCuspNewPiAlgebra (n : ℕ+) :
    heckeTCuspNewPiEnd k s n ∈ heckeTCuspNewPiAlgebra k s :=
  Algebra.subset_adjoin ⟨n, rfl⟩

/-- A `ℂ`-algebra of families of endomorphisms contains the complex Hecke algebra of the new parts
of the characters in `s` exactly when it contains every `Tₙ`. -/
theorem heckeTCuspNewPiAlgebra_le_iff
    (A : Subalgebra ℂ
      (∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype))) :
    heckeTCuspNewPiAlgebra k s ≤ A ↔ ∀ n : ℕ+, heckeTCuspNewPiEnd k s n ∈ A := by
  rw [heckeTCuspNewPiAlgebra_def, Algebra.adjoin_le_iff, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

/-- The Hecke algebra over `F` of the new parts `S_k(N, ψ)ⁿᵉʷ` of the characters `ψ ∈ s`: the
`F`-subalgebra of the product of their complex endomorphism algebras generated by the `Tₙ`. -/
def heckeTCuspNewPiSubfieldAlgebra :
    Subalgebra F
      (∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) :=
  Algebra.adjoin F (Set.range (heckeTCuspNewPiEnd k s))

/-- The defining generators of the Hecke algebra over `F` of the new parts of the characters in
`s`. -/
theorem heckeTCuspNewPiSubfieldAlgebra_def :
    heckeTCuspNewPiSubfieldAlgebra F k s = Algebra.adjoin F (Set.range (heckeTCuspNewPiEnd k s)) :=
  (rfl)

/-- Each `Tₙ` lies in the Hecke algebra over `F` of the new parts of the characters in `s`. -/
@[simp]
theorem heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra (n : ℕ+) :
    heckeTCuspNewPiEnd k s n ∈ heckeTCuspNewPiSubfieldAlgebra F k s :=
  Algebra.subset_adjoin ⟨n, rfl⟩

/-- An `F`-algebra of families of endomorphisms contains the Hecke algebra over `F` of the new
parts of the characters in `s` exactly when it contains every `Tₙ`. -/
theorem heckeTCuspNewPiSubfieldAlgebra_le_iff
    (A : Subalgebra F
      (∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype))) :
    heckeTCuspNewPiSubfieldAlgebra F k s ≤ A ↔ ∀ n : ℕ+, heckeTCuspNewPiEnd k s n ∈ A := by
  rw [heckeTCuspNewPiSubfieldAlgebra_def, Algebra.adjoin_le_iff, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

/-- The Hecke algebra over `F` of the new part `S_k(N, χ)ⁿᵉʷ` of a character `χ`: the
`F`-subalgebra of its complex endomorphism algebra generated by the `Tₙ`. -/
def heckeTCuspNewCharSubfieldAlgebra (χ : (ZMod N)ˣ →* ℂˣ) :
    Subalgebra F (Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) :=
  Algebra.adjoin F (Set.range (heckeTCuspNewCharEnd k χ))

/-- The defining generators of the Hecke algebra over `F` of the new part of a character. -/
theorem heckeTCuspNewCharSubfieldAlgebra_def (χ : (ZMod N)ˣ →* ℂˣ) :
    heckeTCuspNewCharSubfieldAlgebra F k χ =
      Algebra.adjoin F (Set.range (heckeTCuspNewCharEnd k χ)) :=
  (rfl)

/-- Each `Tₙ` lies in the Hecke algebra over `F` of the new part of a character. -/
@[simp]
theorem heckeTCuspNewCharEnd_mem_heckeTCuspNewCharSubfieldAlgebra (χ : (ZMod N)ˣ →* ℂˣ)
    (n : ℕ+) : heckeTCuspNewCharEnd k χ n ∈ heckeTCuspNewCharSubfieldAlgebra F k χ :=
  Algebra.subset_adjoin ⟨n, rfl⟩

/-- An `F`-algebra of endomorphisms of `S_k(N, χ)ⁿᵉʷ` contains the Hecke algebra over `F` of the new
part of `χ` exactly when it contains every `Tₙ`. -/
theorem heckeTCuspNewCharSubfieldAlgebra_le_iff (χ : (ZMod N)ˣ →* ℂˣ)
    (A : Subalgebra F (Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype))) :
    heckeTCuspNewCharSubfieldAlgebra F k χ ≤ A ↔ ∀ n : ℕ+, heckeTCuspNewCharEnd k χ n ∈ A := by
  rw [heckeTCuspNewCharSubfieldAlgebra_def, Algebra.adjoin_le_iff, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

-- `Algebra.adjoin_range_subtype_mk_eq_top` for `heckeTCuspNewPiSubfieldAlgebra F k s` itself:
-- instances on its unfolded `Algebra.adjoin` are not found, or not within the heartbeat limit.
private theorem adjoin_range_heckeTCuspNewPiEnd_eq_top :
    Algebra.adjoin F (Set.range fun n ↦ (⟨heckeTCuspNewPiEnd k s n,
      heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩ :
        heckeTCuspNewPiSubfieldAlgebra F k s)) = ⊤ :=
  Algebra.adjoin_range_subtype_mk_eq_top (heckeTCuspNewPiEnd k s)

variable {F k s}

/-- The component at `ψ ∈ s` of an element of the Hecke algebra over `F` lies in the `F`-algebra
generated by the `Tₙ` on `S_k(N, ψ)ⁿᵉʷ`. -/
theorem apply_mem_heckeTCuspNewCharSubfieldAlgebra (T : heckeTCuspNewPiSubfieldAlgebra F k s)
    {ψ : (ZMod N)ˣ →* ℂˣ} (hψ : ψ ∈ s) :
    T.val ⟨ψ, hψ⟩ ∈ heckeTCuspNewCharSubfieldAlgebra F k ψ := by
  -- `Pi.evalAlgHom` uses the componentwise `F`-algebra structure, not syntactically the one of
  -- the subalgebra, so `AlgHom.map_adjoin` is applied as a term rather than by `rw`
  have h := (AlgHom.map_adjoin (Pi.evalAlgHom F
    (fun ψ : s ↦ Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype))
    ⟨ψ, hψ⟩) (Set.range (heckeTCuspNewPiEnd k s))).le
      (Subalgebra.mem_map.mpr ⟨T.val, T.property, rfl⟩)
  rw [← Set.range_comp] at h
  rw [heckeTCuspNewCharSubfieldAlgebra_def]
  exact h

private theorem exists_apply_basisCharSpace_eq_smul (f : {f : Newform N k // f.χ ∈ s})
    (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    ∃ c : ℂ, T.val ⟨f.val.χ, f.property⟩ (basisCharSpace N k f.val.χ ⟨f.val, rfl⟩) =
      c • basisCharSpace N k f.val.χ ⟨f.val, rfl⟩ :=
  exists_smul_eq_of_mem_adjoin (R := F) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, heckeTCuspNewCharEnd_basisCharSpace n ⟨f.val, rfl⟩⟩)
    (apply_mem_heckeTCuspNewCharSubfieldAlgebra T f.property)

variable (F) in
-- `AlgHom.eigenvalueHomOfJointEigenvector` expects the `F`-algebra structure of the endomorphisms
-- of the `F`-module `S_k(N, ψ)ⁿᵉʷ`, while the subalgebra carries the one obtained through `ℂ`; the
-- evaluation at the nebentypus of `f` is restated as an algebra map for the former.
/-- The `F`-algebra character of the Hecke algebra over `F` associated with a newform `f` whose
nebentypus lies in `s`: the eigenvalue on `f` of the component at the nebentypus of `f`. -/
def heckeTCuspNewPiSubfieldCharacter (f : {f : Newform N k // f.χ ∈ s}) :
    heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[F] ℂ :=
  AlgHom.eigenvalueHomOfJointEigenvector
    { (Pi.evalRingHom
        (fun ψ : s ↦ Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype))
        ⟨f.val.χ, f.property⟩).comp (heckeTCuspNewPiSubfieldAlgebra F k s).val.toRingHom with
      commutes' c := by
        ext v : 1
        exact algebraMap_smul ℂ c v }
    (fun T ↦ (exists_apply_basisCharSpace_eq_smul f T).choose)
    (basisCharSpace N k f.val.χ ⟨f.val, rfl⟩) ((basisCharSpace N k f.val.χ).ne_zero _)
    (fun T ↦ Module.End.mem_eigenspace_iff.mpr
      (exists_apply_basisCharSpace_eq_smul f T).choose_spec)

/-- Every element of the Hecke algebra over `F` acts on a newform `f` with nebentypus in `s`, in
the component of its nebentypus, by the value of the character of `f`. -/
@[simp]
theorem apply_basisCharSpace_eq_heckeTCuspNewPiSubfieldCharacter_smul
    (f : {f : Newform N k // f.χ ∈ s}) (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    T.val ⟨f.val.χ, f.property⟩ (basisCharSpace N k f.val.χ ⟨f.val, rfl⟩) =
      heckeTCuspNewPiSubfieldCharacter F f T • basisCharSpace N k f.val.χ ⟨f.val, rfl⟩ := by
  rw [heckeTCuspNewPiSubfieldCharacter, AlgHom.eigenvalueHomOfJointEigenvector_apply]
  exact (exists_apply_basisCharSpace_eq_smul f T).choose_spec

variable (F) in
/-- The character of a newform sends `Tₙ` to its `n`th Fourier coefficient `aₙ(f)`. -/
@[simp]
theorem heckeTCuspNewPiSubfieldCharacter_apply_heckeTCuspNewPiEnd
    (f : {f : Newform N k // f.χ ∈ s}) (n : ℕ+) :
    heckeTCuspNewPiSubfieldCharacter F f ⟨heckeTCuspNewPiEnd k s n,
      heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩ =
      (qExpansion 1 f.val.toCuspForm).coeff n := by
  apply smul_left_injective ℂ ((basisCharSpace N k f.val.χ).ne_zero ⟨f.val, rfl⟩)
  exact (apply_basisCharSpace_eq_heckeTCuspNewPiSubfieldCharacter_smul f _).symm.trans
    (heckeTCuspNewCharEnd_basisCharSpace n ⟨f.val, rfl⟩)

/-- An element of the Hecke algebra over `F` is determined by its values at the characters of the
newforms with nebentypus in `s`. -/
theorem eq_of_forall_heckeTCuspNewPiSubfieldCharacter_eq
    {T S : heckeTCuspNewPiSubfieldAlgebra F k s}
    (h : ∀ f, heckeTCuspNewPiSubfieldCharacter F f T = heckeTCuspNewPiSubfieldCharacter F f S) :
    T = S := by
  refine Subtype.ext (funext fun ψ ↦ (basisCharSpace N k ψ.val).ext fun g ↦ ?_)
  obtain ⟨ψ, hψ⟩ := ψ
  obtain ⟨g, hg⟩ := g
  dsimp only at hg
  subst hg
  have hT := apply_basisCharSpace_eq_heckeTCuspNewPiSubfieldCharacter_smul ⟨g, hψ⟩ T
  rw [h ⟨g, hψ⟩] at hT
  exact hT.trans (apply_basisCharSpace_eq_heckeTCuspNewPiSubfieldCharacter_smul ⟨g, hψ⟩ S).symm

variable (F k s) in
/-- Distinct newforms with nebentypus in `s` give distinct characters of the Hecke algebra over
`F`: the values at the `Tₙ` are the Fourier coefficients. -/
theorem heckeTCuspNewPiSubfieldCharacter_injective :
    Function.Injective (heckeTCuspNewPiSubfieldCharacter F (k := k) (s := s)) := by
  intro f g h
  apply Subtype.ext
  refine Newform.eq_of_forall_notMem_qExpansion_coeff_eq (S := ∅) ?_
  intro n _ _
  simpa only [heckeTCuspNewPiSubfieldCharacter_apply_heckeTCuspNewPiEnd] using
    DFunLike.congr_fun h ⟨heckeTCuspNewPiEnd k s n,
      heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩

/-- The Hecke algebra over `F` of the new parts of the characters in `s` is commutative, with its
existing operator ring structure. -/
instance instCommRingHeckeTCuspNewPiSubfieldAlgebra :
    CommRing (heckeTCuspNewPiSubfieldAlgebra F k s) where
  -- `Subalgebra.toRing` needs its scalar ring and ambient algebra named: the expected type does
  -- not determine them.
  toRing := Subalgebra.toRing (R := F)
    (A := ∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) _
  mul_comm T S := eq_of_forall_heckeTCuspNewPiSubfieldCharacter_eq fun _ ↦
    (map_mul _ T S).trans ((mul_comm _ _).trans (map_mul _ S T).symm)

/-- The Hecke algebra over `F` of the new parts of the characters in `s` is reduced: it has no
nonzero nilpotent elements. -/
instance instIsReducedHeckeTCuspNewPiSubfieldAlgebra :
    IsReduced (heckeTCuspNewPiSubfieldAlgebra F k s) :=
  isReduced_of_injective
    (AlgHom.pi (heckeTCuspNewPiSubfieldCharacter F (k := k) (s := s)))
    (fun _ _ h ↦ eq_of_forall_heckeTCuspNewPiSubfieldCharacter_eq (congrFun h))

variable (F) in
/-- The character of a newform `f` with nebentypus in `s` maps the Hecke algebra over `F` onto
the field `F(aₙ(f) : n)`. -/
theorem range_heckeTCuspNewPiSubfieldCharacter (f : {f : Newform N k // f.χ ∈ s}) :
    (heckeTCuspNewPiSubfieldCharacter F f).range = (IntermediateField.adjoin F
      (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.val.toCuspForm).coeff n)).toSubalgebra := by
  rw [← Algebra.adjoin_image_eq_range (heckeTCuspNewPiSubfieldCharacter F f)
      (adjoin_range_heckeTCuspNewPiEnd_eq_top F k s),
    ← Set.range_comp, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
  · congr 2
    funext n
    exact heckeTCuspNewPiSubfieldCharacter_apply_heckeTCuspNewPiEnd F f n
  · rintro _ ⟨n, rfl⟩
    exact ((f.val.isIntegral_qExpansion_coeff n).tower_top).isAlgebraic

/-- Every value of the character of a newform `f` lies in the field `F(aₙ(f) : n)` generated over
`F` by its Fourier coefficients. -/
theorem heckeTCuspNewPiSubfieldCharacter_mem_adjoin
    (f : {f : Newform N k // f.χ ∈ s}) (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    heckeTCuspNewPiSubfieldCharacter F f T ∈ IntermediateField.adjoin F
      (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.val.toCuspForm).coeff n) :=
  (range_heckeTCuspNewPiSubfieldCharacter F f).le (AlgHom.mem_range_self _ T)

variable (F) in
/-- The character of a newform `f` with nebentypus in `s`, valued in the field `F(aₙ(f) : n)`. -/
def heckeTCuspNewPiSubfieldCoefficientCharacter (f : {f : Newform N k // f.χ ∈ s}) :
    heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[F]
      IntermediateField.adjoin F (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.val.toCuspForm).coeff n) :=
  (heckeTCuspNewPiSubfieldCharacter F f).codRestrict _
    (heckeTCuspNewPiSubfieldCharacter_mem_adjoin f)

/-- The character of a newform valued in `F(aₙ(f) : n)` takes the values of its character. -/
@[simp]
theorem coe_heckeTCuspNewPiSubfieldCoefficientCharacter_apply
    (f : {f : Newform N k // f.χ ∈ s}) (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    (heckeTCuspNewPiSubfieldCoefficientCharacter F f T : ℂ) =
      heckeTCuspNewPiSubfieldCharacter F f T :=
  (rfl)

variable (F) in
/-- The character of a newform valued in `F(aₙ(f) : n)` sends `Tₙ` to `aₙ(f)`. -/
@[simp]
theorem heckeTCuspNewPiSubfieldCoefficientCharacter_apply_heckeTCuspNewPiEnd
    (f : {f : Newform N k // f.χ ∈ s}) (n : ℕ+) :
    heckeTCuspNewPiSubfieldCoefficientCharacter F f ⟨heckeTCuspNewPiEnd k s n,
      heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩ =
      ⟨(qExpansion 1 f.val.toCuspForm).coeff n, IntermediateField.subset_adjoin F _ ⟨n, rfl⟩⟩ :=
  Subtype.ext (heckeTCuspNewPiSubfieldCharacter_apply_heckeTCuspNewPiEnd F f n)

variable (F k s) in
/-- The Hecke algebra over `F` of the new parts of the characters in `s` is finite-dimensional.
It embeds into the product of the fields `F(aₙ(f) : n)` over the newforms `f` with nebentypus in
`s`, and each of these lies in the compositum of `F` with the number field `K_f`. -/
theorem heckeTCuspNewPiSubfieldAlgebra_finite :
    Module.Finite F (heckeTCuspNewPiSubfieldAlgebra F k s) := by
  have (f : {f : Newform N k // f.χ ∈ s}) : Module.Finite F
      (IntermediateField.adjoin F (Set.range fun n : ℕ+ ↦
        (qExpansion 1 f.val.toCuspForm).coeff n)) := by
    have : Module.Finite F (IntermediateField.adjoin F (CoefficientField f.val : Set ℂ)) :=
      Module.rank_lt_aleph0_iff.mp
        ((IntermediateField.adjoin_rank_le_of_isAlgebraic_right F _).trans_lt
          (Module.rank_lt_aleph0_iff.mpr inferInstance))
    have hle := IntermediateField.adjoin.mono F _ _
      (Set.range_subset_iff.mpr (coeff_mem_CoefficientField f.val))
    exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  exact Module.Finite.of_injective
    (LinearMap.pi fun f ↦ (heckeTCuspNewPiSubfieldCoefficientCharacter F f).toLinearMap)
    fun _ _ h ↦ eq_of_forall_heckeTCuspNewPiSubfieldCharacter_eq fun f ↦
      congrArg Subtype.val (congrFun h f)

variable (F k s) in
/-- The Hecke algebra over `F` of the new parts of the characters in `s` is semisimple. -/
theorem isSemisimpleRing_heckeTCuspNewPiSubfieldAlgebra :
    IsSemisimpleRing (heckeTCuspNewPiSubfieldAlgebra F k s) := by
  have := heckeTCuspNewPiSubfieldAlgebra_finite F k s
  have : IsArtinianRing (heckeTCuspNewPiSubfieldAlgebra F k s) :=
    .of_finite F (heckeTCuspNewPiSubfieldAlgebra F k s)
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

variable (F k s) in
/-- The Hecke algebra over `F` of the new parts of the characters in `s` is étale. -/
theorem heckeTCuspNewPiSubfieldAlgebra_etale :
    Algebra.Etale F (heckeTCuspNewPiSubfieldAlgebra F k s) :=
  algebraEtale_iff_finite_and_isReduced.mpr
    ⟨heckeTCuspNewPiSubfieldAlgebra_finite F k s, inferInstance⟩

variable (F) in
/-- The character of a newform with nebentypus in `s` valued in `F(aₙ(f) : n)` is surjective. -/
theorem heckeTCuspNewPiSubfieldCoefficientCharacter_surjective
    (f : {f : Newform N k // f.χ ∈ s}) :
    Function.Surjective (heckeTCuspNewPiSubfieldCoefficientCharacter F f) := by
  rintro ⟨x, hx⟩
  obtain ⟨T, hT⟩ : x ∈ (heckeTCuspNewPiSubfieldCharacter F f).range := by
    rwa [range_heckeTCuspNewPiSubfieldCharacter F f]
  exact ⟨T, Subtype.ext ((coe_heckeTCuspNewPiSubfieldCoefficientCharacter_apply f T).trans hT)⟩

/-- Two `F`-algebra homomorphisms out of the Hecke algebra over `F` of the new parts of the
characters in `s` are equal when they agree at every `Tₙ`. -/
@[ext]
theorem heckeTCuspNewPiSubfieldAlgebra_algHom_ext {B : Type*} [Semiring B] [Algebra F B]
    {φ₁ φ₂ : heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[F] B}
    (h : ∀ n : ℕ+, φ₁ ⟨heckeTCuspNewPiEnd k s n,
        heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩ =
      φ₂ ⟨heckeTCuspNewPiEnd k s n,
        heckeTCuspNewPiEnd_mem_heckeTCuspNewPiSubfieldAlgebra F k s n⟩) :
    φ₁ = φ₂ := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_heckeTCuspNewPiEnd_eq_top F k s) ?_
  rintro _ ⟨n, rfl⟩
  exact h n

/-- Every `F`-algebra character of the Hecke algebra over `F` of the new parts of the characters
in `s` is the character of a newform `f` with nebentypus in `s`, valued in `F(aₙ(f) : n)`,
followed by an `F`-embedding of that field. -/
theorem exists_algHom_comp_heckeTCuspNewPiSubfieldCoefficientCharacter_eq
    (φ : heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[F] ℂ) :
    ∃ (f : {f : Newform N k // f.χ ∈ s})
      (σ : IntermediateField.adjoin F (Set.range fun n : ℕ+ ↦
        (qExpansion 1 f.val.toCuspForm).coeff n) →ₐ[F] ℂ),
      σ.comp (heckeTCuspNewPiSubfieldCoefficientCharacter F f) = φ := by
  have : Fintype {f : Newform N k // f.χ ∈ s} := Fintype.ofFinite _
  -- the kernels of the newform characters meet in zero, so the prime kernel of `φ` contains one
  have hinf : Finset.univ.inf (fun f : {f : Newform N k // f.χ ∈ s} ↦
      RingHom.ker (heckeTCuspNewPiSubfieldCharacter F f :
        heckeTCuspNewPiSubfieldAlgebra F k s →+* ℂ)) ≤
      RingHom.ker (φ : heckeTCuspNewPiSubfieldAlgebra F k s →+* ℂ) := fun T hT ↦ by
    obtain rfl : T = 0 := by
      refine eq_of_forall_heckeTCuspNewPiSubfieldCharacter_eq fun f ↦ ?_
      have := Submodule.mem_finsetInf.mp hT f (Finset.mem_univ f)
      rw [RingHom.mem_ker, RingHom.coe_coe] at this
      rw [this, map_zero]
    exact zero_mem _
  obtain ⟨f, -, hf⟩ := (RingHom.ker_isPrime _).inf_le'.mp hinf
  -- the character valued in `F(aₙ(f) : n)` has the kernel of the complex-valued one
  exact ⟨f, _, AlgHom.liftOfSurjective_comp _
    (heckeTCuspNewPiSubfieldCoefficientCharacter_surjective F f) φ fun T hT ↦
      hf (RingHom.mem_ker.mpr (congrArg Subtype.val (RingHom.mem_ker.mp hT)))⟩

/-- **Galois stability.** Let `f` be a newform with nebentypus `χ_f ∈ s`, and suppose that `s`
contains `τ ∘ χ_f` for every automorphism `τ` of `ℂ` fixing `F`. Then the character of `f` followed
by an `F`-embedding `σ` of `F(aₙ(f) : n)` is the character of a newform with nebentypus in `s`: the
Galois conjugate of `f` with Fourier coefficients `σ(aₙ(f))`
(`HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`). -/
theorem exists_heckeTCuspNewPiSubfieldCharacter_eq_comp (f : {f : Newform N k // f.χ ∈ s})
    (hf : ∀ τ : ℂ ≃ₐ[F] ℂ, (Units.map (τ : ℂ →* ℂ)).comp f.val.χ ∈ s)
    (σ : IntermediateField.adjoin F (Set.range fun n : ℕ+ ↦
      (qExpansion 1 f.val.toCuspForm).coeff n) →ₐ[F] ℂ) :
    ∃ g, heckeTCuspNewPiSubfieldCharacter F g =
      σ.comp (heckeTCuspNewPiSubfieldCoefficientCharacter F f) := by
  -- `F(aₙ(f) : n)` is algebraic over `F`, so `σ` extends to an automorphism `τ` of `ℂ` fixing `F`
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Set.range fun n : ℕ+ ↦
      (qExpansion 1 f.val.toCuspForm).coeff n)) := IntermediateField.isAlgebraic_adjoin
    (by rintro _ ⟨n, rfl⟩; exact (f.val.isIntegral_qExpansion_coeff n).tower_top)
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic _ σ
  obtain ⟨g, hgχ, hg⟩ := f.val.exists_χ_eq_and_qExpansion_eq_map τ.toRingEquiv
  refine ⟨⟨g, hgχ ▸ hf τ⟩, heckeTCuspNewPiSubfieldAlgebra_algHom_ext fun n ↦ ?_⟩
  rw [heckeTCuspNewPiSubfieldCharacter_apply_heckeTCuspNewPiEnd, AlgHom.comp_apply,
    heckeTCuspNewPiSubfieldCoefficientCharacter_apply_heckeTCuspNewPiEnd, ← hτ]
  simp [hg]

variable (F k s) in
/-- The set `s` of characters contains the conjugate `τ ∘ χ_f` of the nebentypus `χ_f` of every
newform `f` of weight `k` with `χ_f ∈ s`, for every automorphism `τ` of `ℂ` fixing `F`: the
condition under which the characters of the Hecke algebra over `F` of the new parts of the
characters in `s` are those of the newforms, and its base change to `ℂ` is the complex algebra. -/
def IsNebentypusGaloisStable : Prop :=
  ∀ (f : {f : Newform N k // f.χ ∈ s}) (τ : ℂ ≃ₐ[F] ℂ), (Units.map (τ : ℂ →* ℂ)).comp f.val.χ ∈ s

variable (F k s) in
/-- The defining property of `TauCeti.IsNebentypusGaloisStable`. -/
theorem isNebentypusGaloisStable_def :
    IsNebentypusGaloisStable F k s ↔ ∀ (f : {f : Newform N k // f.χ ∈ s}) (τ : ℂ ≃ₐ[F] ℂ),
      (Units.map (τ : ℂ →* ℂ)).comp f.val.χ ∈ s :=
  Iff.rfl

variable (k) in
/-- A set of characters stable under the automorphisms of `ℂ` fixing `F` contains the conjugates
`τ ∘ χ_f` of the nebentypus characters of its newforms. -/
theorem isNebentypusGaloisStable_of_forall_mem
    (hs : ∀ τ : ℂ ≃ₐ[F] ℂ, ∀ ψ ∈ s, (Units.map (τ : ℂ →* ℂ)).comp ψ ∈ s) :
    IsNebentypusGaloisStable F k s :=
  fun f τ ↦ hs τ _ f.property

variable (k) in
/-- **A single character over its character field.** The automorphisms of `ℂ` fixing the character
field `ℚ(χ)` fix `χ` (`TauCeti.units_map_comp_char_eq_self`), so `{χ}` is stable over `ℚ(χ)`. -/
theorem isNebentypusGaloisStable_CharacterField_singleton (χ : (ZMod N)ˣ →* ℂˣ) :
    IsNebentypusGaloisStable (CharacterField χ) k {χ} := fun f τ ↦ by
  rw [Set.mem_singleton_iff.mp f.property]
  exact Set.mem_singleton_iff.mpr (units_map_comp_char_eq_self χ τ)

/-- **The characters of the Hecke algebra over `F` are the newforms.** If `s` contains `τ ∘ χ_f`
for every newform `f` with nebentypus `χ_f ∈ s` and every automorphism `τ` of `ℂ` fixing `F`, every
`F`-algebra character of the Hecke algebra over `F` of the new parts of the characters in `s` is
the character of exactly one newform with nebentypus in `s`. -/
theorem heckeTCuspNewPiSubfieldCharacter_bijective
    (hs : IsNebentypusGaloisStable F k s) :
    Function.Bijective (heckeTCuspNewPiSubfieldCharacter F (k := k) (s := s)) := by
  refine ⟨heckeTCuspNewPiSubfieldCharacter_injective F k s, fun φ ↦ ?_⟩
  obtain ⟨f, σ, rfl⟩ := exists_algHom_comp_heckeTCuspNewPiSubfieldCoefficientCharacter_eq φ
  exact exists_heckeTCuspNewPiSubfieldCharacter_eq_comp f (hs f) σ

variable (F k s) in
/-- If `s` contains `τ ∘ χ_f` for every newform `f` with nebentypus `χ_f ∈ s` and every
automorphism `τ` of `ℂ` fixing `F`, the newforms with nebentypus in `s` are in bijection with the
`F`-algebra characters of the Hecke algebra over `F` of the new parts of the characters in `s`,
through `heckeTCuspNewPiSubfieldCharacter`. -/
def heckeTCuspNewPiSubfieldCharacterEquiv
    (hs : IsNebentypusGaloisStable F k s) :
    {f : Newform N k // f.χ ∈ s} ≃ (heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[F] ℂ) :=
  Equiv.ofBijective _ (heckeTCuspNewPiSubfieldCharacter_bijective hs)

/-- The bijection `heckeTCuspNewPiSubfieldCharacterEquiv` sends a newform to its character. -/
@[simp]
theorem heckeTCuspNewPiSubfieldCharacterEquiv_apply
    (hs : IsNebentypusGaloisStable F k s)
    (f : {f : Newform N k // f.χ ∈ s}) :
    heckeTCuspNewPiSubfieldCharacterEquiv F k s hs f = heckeTCuspNewPiSubfieldCharacter F f :=
  (rfl)

variable (F k s) in
/-- **After `⊗_F ℂ`, the characters of the Hecke algebra over `F` are the newforms.** If `s`
contains `τ ∘ χ_f` for every newform `f` with nebentypus `χ_f ∈ s` and every automorphism `τ` of
`ℂ` fixing `F`, the newforms with nebentypus in `s` are in bijection with the `ℂ`-algebra
characters of `ℂ ⊗_F H`, where `H` is the Hecke algebra over `F` of the new parts of the characters
in `s`: the newform `f` gives the character `c ⊗ T ↦ c · λ_f(T)`. -/
def heckeTCuspNewPiSubfieldCharacterEquivBaseChange
    (hs : IsNebentypusGaloisStable F k s) :
    {f : Newform N k // f.χ ∈ s} ≃ (ℂ ⊗[F] heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[ℂ] ℂ) :=
  (heckeTCuspNewPiSubfieldCharacterEquiv F k s hs).trans (AlgHom.liftEquiv _ _ _ _)

/-- The base-changed character of a newform `f` sends `c ⊗ T` to `c · λ_f(T)`. -/
@[simp]
theorem heckeTCuspNewPiSubfieldCharacterEquivBaseChange_apply_tmul
    (hs : IsNebentypusGaloisStable F k s)
    (f : {f : Newform N k // f.χ ∈ s}) (c : ℂ) (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    heckeTCuspNewPiSubfieldCharacterEquivBaseChange F k s hs f (c ⊗ₜ T) =
      c * heckeTCuspNewPiSubfieldCharacter F f T :=
  (rfl)

/-- The `ℂ`-algebra map `c ⊗ T ↦ c • T` from the base change of the Hecke algebra over `F`. -/
private def baseChangeLift :
    ℂ ⊗[F] heckeTCuspNewPiSubfieldAlgebra F k s →ₐ[ℂ]
      ∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype) :=
  AlgHom.liftEquiv _ _ _ _ (heckeTCuspNewPiSubfieldAlgebra F k s).val

private theorem baseChangeLift_tmul (c : ℂ) (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    baseChangeLift (F := F) (k := k) (s := s) (c ⊗ₜ T) = c • T.val :=
  AlgHom.liftEquiv_tmul _ c T

-- On the basis vector of a newform, the base change acts by the corresponding character.
private theorem baseChangeLift_apply_basisCharSpace
    (hs : IsNebentypusGaloisStable F k s)
    (x : ℂ ⊗[F] heckeTCuspNewPiSubfieldAlgebra F k s) (f : {f : Newform N k // f.χ ∈ s}) :
    baseChangeLift (F := F) x ⟨f.val.χ, f.property⟩ (basisCharSpace N k f.val.χ ⟨f.val, rfl⟩) =
      heckeTCuspNewPiSubfieldCharacterEquivBaseChange F k s hs f x •
        basisCharSpace N k f.val.χ ⟨f.val, rfl⟩ := by
  induction x using TensorProduct.inductionOn with
  | tmul c T =>
    rw [heckeTCuspNewPiSubfieldCharacterEquivBaseChange_apply_tmul, mul_smul,
      ← apply_basisCharSpace_eq_heckeTCuspNewPiSubfieldCharacter_smul, baseChangeLift_tmul,
      Pi.smul_apply, LinearMap.smul_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, LinearMap.add_apply, hx, hy, add_smul]

private theorem baseChangeLift_injective
    (hs : IsNebentypusGaloisStable F k s) :
    Function.Injective (baseChangeLift (F := F) (k := k) (s := s)) := by
  have := heckeTCuspNewPiSubfieldAlgebra_etale F k s
  have := heckeTCuspNewPiSubfieldAlgebra_finite F k s
  have : IsReduced (ℂ ⊗[F] heckeTCuspNewPiSubfieldAlgebra F k s) :=
    Algebra.FormallyUnramified.isReduced_of_field ℂ _
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hx0
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := ℂ) (K := ℂ) hx0
  obtain ⟨f, rfl⟩ := (heckeTCuspNewPiSubfieldCharacterEquivBaseChange F k s hs).surjective φ
  have h := baseChangeLift_apply_basisCharSpace hs x f
  rw [hx, Pi.zero_apply, LinearMap.zero_apply] at h
  exact hφ ((smul_eq_zero.mp h.symm).resolve_right ((basisCharSpace N k f.val.χ).ne_zero _))

-- The base change is generated over `ℂ` by the `1 ⊗ Tₙ`, which the map sends to the `Tₙ`.
private theorem range_baseChangeLift :
    (baseChangeLift (F := F) (k := k) (s := s)).range = heckeTCuspNewPiAlgebra k s := by
  rw [← Algebra.adjoin_image_eq_range (baseChangeLift (F := F) (k := k) (s := s))
      (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := ℂ) _
        (adjoin_range_heckeTCuspNewPiEnd_eq_top F k s)),
    Set.image_image, ← Set.range_comp, heckeTCuspNewPiAlgebra_def]
  congr 2
  funext n
  exact (baseChangeLift_tmul 1 _).trans (one_smul ℂ _)

variable (F k s) in
/-- **Base change recovers the complex Hecke algebra.** If `s` contains `τ ∘ χ_f` for every newform
`f` with nebentypus `χ_f ∈ s` and every automorphism `τ` of `ℂ` fixing `F`, the map `c ⊗ T ↦ c • T`
is an isomorphism from `ℂ ⊗_F H`, where `H` is the Hecke algebra over `F` of the new parts of the
characters in `s`, onto their complex Hecke algebra. -/
def heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv
    (hs : IsNebentypusGaloisStable F k s) :
    ℂ ⊗[F] heckeTCuspNewPiSubfieldAlgebra F k s ≃ₐ[ℂ] heckeTCuspNewPiAlgebra k s :=
  (AlgEquiv.ofInjective (baseChangeLift (F := F) (k := k) (s := s))
    (baseChangeLift_injective hs)).trans (Subalgebra.equivOfEq _ _ range_baseChangeLift)

/-- The base change isomorphism sends `c ⊗ T` to `c • T`. -/
@[simp]
theorem coe_heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv_tmul
    (hs : IsNebentypusGaloisStable F k s) (c : ℂ)
    (T : heckeTCuspNewPiSubfieldAlgebra F k s) :
    (heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv F k s hs (c ⊗ₜ T) :
        ∀ ψ : s, Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) =
      c • (T : ∀ ψ : s,
        Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) :=
  (rfl)

/-! ### A single character -/

section Singleton

variable (χ : (ZMod N)ˣ →* ℂˣ)

/-- The scalar action of `F` on the Hecke algebra over `F` of the new parts of the characters in
`s`, named because `≃ₐ[F]` needs it: instance search otherwise finds it only after going through
the normed structures of `ℂ`, beyond the heartbeat limit. -/
instance instSMulHeckeTCuspNewPiSubfieldAlgebra : SMul F (heckeTCuspNewPiSubfieldAlgebra F k s) :=
  Algebra.toSMul

/-- The scalar action of `F` on the Hecke algebra over `F` of the new part of a character, named
for the same reason. -/
instance instSMulHeckeTCuspNewCharSubfieldAlgebra :
    SMul F (heckeTCuspNewCharSubfieldAlgebra F k χ) :=
  Algebra.toSMul

/-- The `SMul F` of an `F`-subalgebra, a local instance in this section: `≃ₐ[F]` needs it on the
image subalgebra through which `heckeTCuspNewPiSubfieldAlgebraSingletonEquiv` passes, where
instance search otherwise exceeds the heartbeat limit as for the two instances above. -/
private abbrev subalgebraSMul {A : Type*} [Semiring A] [Algebra F A] (S : Subalgebra F A) :
    SMul F S :=
  Algebra.toSMul

attribute [local instance] subalgebraSMul

variable (k) in
-- Evaluation at `χ` is injective on families indexed by `{χ}`.
private theorem injective_evalAlgHom_singleton :
    Function.Injective (Pi.evalAlgHom ℂ (fun ψ : ({χ} : Set ((ZMod N)ˣ →* ℂˣ)) ↦
      Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype)) ⟨χ, rfl⟩) :=
  fun T T' h ↦ funext fun ψ ↦ by
    obtain rfl := Subsingleton.elim ψ ⟨χ, rfl⟩
    simpa using h

variable (k) in
private theorem map_evalAlgHom_heckeTCuspNewPiAlgebra :
    (heckeTCuspNewPiAlgebra k {χ}).map (Pi.evalAlgHom ℂ _ ⟨χ, rfl⟩) =
      heckeTCuspNewCharAlgebra k χ := by
  rw [heckeTCuspNewPiAlgebra_def, AlgHom.map_adjoin, ← Set.range_comp,
    heckeTCuspNewCharAlgebra_def]
  congr 2

variable (k) in
/-- **The complex Hecke algebra of a single character.** For `s = {χ}`, evaluation at `χ` is an
isomorphism from the complex Hecke algebra of the new parts of the characters in `{χ}` onto the
complex Hecke algebra `TauCeti.heckeTCuspNewCharAlgebra k χ` of `S_k(N, χ)ⁿᵉʷ`, sending each
`heckeTCuspNewPiEnd k {χ} n` to `heckeTCuspNewCharEnd k χ n`. -/
def heckeTCuspNewPiAlgebraSingletonEquiv :
    heckeTCuspNewPiAlgebra k {χ} ≃ₐ[ℂ] heckeTCuspNewCharAlgebra k χ :=
  ((heckeTCuspNewPiAlgebra k {χ}).equivMapOfInjective _
    (injective_evalAlgHom_singleton k χ)).trans
    (Subalgebra.equivOfEq _ _ (map_evalAlgHom_heckeTCuspNewPiAlgebra k χ))

/-- The isomorphism `heckeTCuspNewPiAlgebraSingletonEquiv` is evaluation at `χ`. -/
@[simp]
theorem coe_heckeTCuspNewPiAlgebraSingletonEquiv_apply (T : heckeTCuspNewPiAlgebra k {χ}) :
    (heckeTCuspNewPiAlgebraSingletonEquiv k χ T :
      Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) = T.val ⟨χ, rfl⟩ :=
  (rfl)

variable (F k) in
private theorem injective_restrictScalars_evalAlgHom_singleton :
    Function.Injective ((Pi.evalAlgHom ℂ (fun ψ : ({χ} : Set ((ZMod N)ˣ →* ℂˣ)) ↦
      Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k ψ.val).subtype))
        ⟨χ, rfl⟩).restrictScalars F) := by
  rw [AlgHom.coe_restrictScalars']
  exact injective_evalAlgHom_singleton k χ

variable (F k) in
private theorem map_evalAlgHom_heckeTCuspNewPiSubfieldAlgebra :
    (heckeTCuspNewPiSubfieldAlgebra F k {χ}).map
      ((Pi.evalAlgHom ℂ _ ⟨χ, rfl⟩).restrictScalars F) =
        heckeTCuspNewCharSubfieldAlgebra F k χ := by
  rw [heckeTCuspNewPiSubfieldAlgebra_def, AlgHom.map_adjoin, ← Set.range_comp,
    heckeTCuspNewCharSubfieldAlgebra_def]
  congr 2

variable (F k) in
/-- **The Hecke algebra over `F` of a single character.** For `s = {χ}`, evaluation at `χ` is an
isomorphism from the Hecke algebra over `F` of the new parts of the characters in `{χ}` onto the
algebra `TauCeti.heckeTCuspNewCharSubfieldAlgebra F k χ` the `Tₙ` generate over `F` inside the
endomorphisms of `S_k(N, χ)ⁿᵉʷ`. -/
def heckeTCuspNewPiSubfieldAlgebraSingletonEquiv :
    heckeTCuspNewPiSubfieldAlgebra F k {χ} ≃ₐ[F] heckeTCuspNewCharSubfieldAlgebra F k χ :=
  ((heckeTCuspNewPiSubfieldAlgebra F k {χ}).equivMapOfInjective _
    (injective_restrictScalars_evalAlgHom_singleton F k χ)).trans
    (Subalgebra.equivOfEq _ _ (map_evalAlgHom_heckeTCuspNewPiSubfieldAlgebra F k χ))

/-- The isomorphism `heckeTCuspNewPiSubfieldAlgebraSingletonEquiv` is evaluation at `χ`. -/
@[simp]
theorem coe_heckeTCuspNewPiSubfieldAlgebraSingletonEquiv_apply
    (T : heckeTCuspNewPiSubfieldAlgebra F k {χ}) :
    (heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ T :
      Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) = T.val ⟨χ, rfl⟩ :=
  (rfl)

/-- The inverse of `heckeTCuspNewPiSubfieldAlgebraSingletonEquiv` sends `T` to the family whose
value at `χ` is `T`. -/
@[simp]
theorem coe_heckeTCuspNewPiSubfieldAlgebraSingletonEquiv_symm_apply
    (T : heckeTCuspNewCharSubfieldAlgebra F k χ) :
    ((heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ).symm T).val ⟨χ, rfl⟩ =
      (T : Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) := by
  rw [← coe_heckeTCuspNewPiSubfieldAlgebraSingletonEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The Hecke algebra over `F` of the new part of a character is commutative, with its existing
operator ring structure. -/
instance instCommRingHeckeTCuspNewCharSubfieldAlgebra :
    CommRing (heckeTCuspNewCharSubfieldAlgebra F k χ) where
  -- As in `instCommRingHeckeTCuspNewPiSubfieldAlgebra`, `Subalgebra.toRing` needs its scalar ring
  -- and ambient algebra named.
  toRing := Subalgebra.toRing (R := F)
    (A := Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) _
  -- The structure fields of the isomorphism avoid the slow `MulHomClass` search on these types.
  mul_comm T S := by
    have e := (heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ).symm
    exact e.injective ((e.map_mul' T S).trans ((mul_comm _ _).trans (e.map_mul' S T).symm))

variable (F k) in
/-- **Base change for a single character.** If `{χ}` is stable over `F`, for instance over the
character field `ℚ(χ)` (`TauCeti.isNebentypusGaloisStable_CharacterField_singleton`), the map
`c ⊗ T ↦ c • T` is an isomorphism from `ℂ ⊗_F H`, where `H` is the algebra the `Tₙ` generate over
`F` inside the endomorphisms of `S_k(N, χ)ⁿᵉʷ`, onto the complex Hecke algebra
`TauCeti.heckeTCuspNewCharAlgebra k χ` of `S_k(N, χ)ⁿᵉʷ`. -/
def heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv (hχ : IsNebentypusGaloisStable F k {χ}) :
    ℂ ⊗[F] heckeTCuspNewCharSubfieldAlgebra F k χ ≃ₐ[ℂ] heckeTCuspNewCharAlgebra k χ :=
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ).symm).trans
    ((heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv F k {χ} hχ).trans
      (heckeTCuspNewPiAlgebraSingletonEquiv k χ))

-- The base change for a single character is the composite of the three isomorphisms above.
private theorem heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv_apply
    (hχ : IsNebentypusGaloisStable F k {χ}) (x : ℂ ⊗[F] heckeTCuspNewCharSubfieldAlgebra F k χ) :
    heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv F k χ hχ x =
      heckeTCuspNewPiAlgebraSingletonEquiv k χ
        (heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv F k {χ} hχ
          (Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)
            (heckeTCuspNewPiSubfieldAlgebraSingletonEquiv F k χ).symm x)) :=
  rfl

/-- The base change isomorphism for a single character sends `c ⊗ T` to `c • T`. -/
@[simp]
theorem coe_heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv_tmul
    (hχ : IsNebentypusGaloisStable F k {χ}) (c : ℂ) (T : heckeTCuspNewCharSubfieldAlgebra F k χ) :
    (heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv F k χ hχ (c ⊗ₜ T) :
      Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) =
        c • (T : Module.End ℂ ((cuspFormsNew N k).comap (cuspFormCharSpace k χ).subtype)) := by
  rw [heckeTCuspNewCharSubfieldAlgebraBaseChangeEquiv_apply]
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.toAlgHom_apply, AlgEquiv.coe_refl, id_eq,
    coe_heckeTCuspNewPiAlgebraSingletonEquiv_apply,
    coe_heckeTCuspNewPiSubfieldAlgebraBaseChangeEquiv_tmul, Pi.smul_apply,
    coe_heckeTCuspNewPiSubfieldAlgebraSingletonEquiv_symm_apply]

end Singleton

end TauCeti
