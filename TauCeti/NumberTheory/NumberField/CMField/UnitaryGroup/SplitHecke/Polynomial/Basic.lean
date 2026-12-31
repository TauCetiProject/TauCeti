/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Split-place Hecke polynomials and eigenforms for the finite adelic unitary group

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), and `ρ` a representation of `G_f` on an `A`-module `W` over
a commutative ring `A`. At a split finite place `w` of `E` (`w.conjPlace ≠ w`) with residue
cardinality `q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`, `SplitHecke/Basic.lean` defines the spherical
subspace `ρ.splitSphericalVectors w hw` and the Hecke operators
`T_{w,j} = ρ.splitHeckeOperator w hw j`.

A vector `v : W` **has Hecke polynomial `P ∈ A[X]` at `w`**
(`Representation.HasSplitHeckePolynomialAt`) if `v` is spherical at `w` and there is a sequence
`t : Fin (n + 1) → A` of eigenvalues with `T_{w,j} v = t j • v` for all `j : Fin (n + 1)` such
that `P` is the `GL_n` Hecke polynomial
`TauCeti.glnHeckePolynomial n (q_w : A) t = ∑_{j=0}^n (-1)^j q_w^{j(j-1)/2} t_j X^{n-j}`.
When scalar multiplication `a ↦ a • v` is injective (for instance, for any nonzero vector over a
field), `T_{w,0} v = v` forces `t 0 = 1`, so `P` is unique, monic, and of degree `n` (when `A` is
nontrivial).

Building on `HasSplitHeckePolynomialAt`, a nonzero vector `v` is a **split Hecke eigenform** for a
system `P` of polynomials (`Representation.IsSplitHeckeEigenform`) if for all but finitely many
places `w` whose residue cardinality is prime, `w` is split and `v` has Hecke polynomial `P w` at
`w`. It is **spherical off a set `S`** of places (`Representation.IsSphericalOff`) if `v ≠ 0`, `v`
is fixed by the elements of `K₀` trivial on `S`, and `v` has Hecke polynomial `P w` at every split
`w` with `w ∉ S` and `w.conjPlace ∉ S`.

## Main definitions

* `Representation.HasSplitHeckePolynomialAt ρ w hw v P`: `v` is spherical at the split place `w`
  and its Hecke eigenvalues `t : Fin (n + 1) → A` assemble into `P = glnHeckePolynomial n q_w t`.
* `Representation.IsSplitHeckeEigenform ρ v P`: `v ≠ 0` and cofinitely many prime-norm places are
  split with Hecke polynomial `P w`.
* `Representation.IsSphericalOff ρ S v P`: `v ≠ 0`, fixed by `K₀ ∩ supportedOn Sᶜ`, and with Hecke
  polynomial `P w` at every split `w` outside `S ∪ conj(S)`.

## Main results

* `Representation.hasSplitHeckePolynomialAt_iff`,
  `Representation.hasSplitHeckePolynomialAt_glnHeckePolynomial`,
  `Representation.HasSplitHeckePolynomialAt.mem_splitSphericalVectors`,
  `Representation.HasSplitHeckePolynomialAt.exists_eigenvalues`: characteristic API for
  `HasSplitHeckePolynomialAt`.
* `Representation.HasSplitHeckePolynomialAt.exists_eigenvalues_zero_eq_one`,
  `Representation.HasSplitHeckePolynomialAt.monic`,
  `Representation.HasSplitHeckePolynomialAt.natDegree_eq`,
  `Representation.HasSplitHeckePolynomialAt.unique`: when `a ↦ a • v` is injective, the zeroth
  eigenvalue is `1`, so `P` is monic, of degree `n` (when `A` is nontrivial), and unique.
* `Representation.HasSplitHeckePolynomialAt.coeff_smul`,
  `Representation.HasSplitHeckePolynomialAt.smul`,
  `Representation.HasSplitHeckePolynomialAt.map`,
  `Representation.HasSplitHeckePolynomialAt.map_semilinear`,
  `Representation.HasSplitHeckePolynomialAt.of_map`,
  `Representation.HasSplitHeckePolynomialAt.apply_of_mem_supportedOn`: coefficient action and
  stability under scalars, intertwiners of `ρ ∘ ι_w` (reflected by injective ones), and group
  elements trivial at `{w, conj w}`.
* `Representation.isSplitHeckeEigenform_iff`, `Representation.IsSplitHeckeEigenform.ne_zero`,
  `Representation.IsSplitHeckeEigenform.eventually`,
  `Representation.IsSplitHeckeEigenform.eventually_eq`,
  `Representation.IsSplitHeckeEigenform.map`, `Representation.IsSplitHeckeEigenform.of_map`,
  `Subrepresentation.isSplitHeckeEigenform_toRepresentation_iff`: characteristic API, eventual
  uniqueness, and stability under intertwiners (reflected by injective ones) and
  subrepresentations for `IsSplitHeckeEigenform`.
* `Representation.isSphericalOff_iff`, `Representation.IsSphericalOff.ne_zero`,
  `Representation.IsSphericalOff.apply_eq`,
  `Representation.IsSphericalOff.hasSplitHeckePolynomialAt`,
  `Representation.IsSphericalOff.mono`,
  `Representation.IsSphericalOff.map`, `Representation.IsSphericalOff.of_map`: characteristic API,
  monotonicity in `S` and stability under injective intertwiners, in both directions, for
  `IsSphericalOff`.
* `Subrepresentation.isSphericalOff_toRepresentation_iff`: a vector of a subrepresentation is
  spherical off `S` there exactly when it is in the ambient representation.
* `Representation.IsSphericalOff.isSplitHeckeEigenform`: a vector spherical off a finite set is a
  split Hecke eigenform.

## Attribution

Adapted and generalized from `New.HasHeckePolyAt`, `New.IsEigenform`, `New.IsSphericalOff`,
`New.HasHeckePolyAt.isMonicOfDegree`, and `New.HasHeckePolyAt.unique` in
`grh/src/Lib/GaloisRep/Main/Defs.lean` and `grh/src/Lib/GaloisRep/Main/OddRank.lean` of
https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC), using Tau Ceti's
`TauCeti.glnHeckePolynomial` and `Representation.splitHeckeOperator` for arbitrary representations
over a commutative ring.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W]

/-- A vector `v` of a representation `ρ` of `G_f` **has Hecke polynomial `P`** at a split finite
place `w` (`w.conjPlace ≠ w`): `v` is spherical at `w`, and there are eigenvalues
`t : Fin (n + 1) → A` with `T_{w,j} v = t j • v` for every `j : Fin (n + 1)` such that
`P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t`. -/
def HasSplitHeckePolynomialAt (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (v : W) (P : A[X]) : Prop :=
  v ∈ ρ.splitSphericalVectors w hw ∧
    ∃ t : Fin (n + 1) → A,
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v

/-- A vector `v` is a **split Hecke eigenform** for a system `P` of polynomials if `v ≠ 0` and, for
all but finitely many finite places `w` of `E`, whenever `Nat.card (𝓞 E ⧸ w.asIdeal)` is prime,
`w` is split (`w.conjPlace ≠ w`) and `v` has Hecke polynomial `P w` at `w`. -/
def IsSplitHeckeEigenform (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
        ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w)

/-- A vector `v` is **spherical off a set `S`** of finite places with Hecke polynomials `P` if
`v ≠ 0`, `v` is fixed by `K₀ ∩ supportedOn Sᶜ`, and `v` has Hecke polynomial `P w` at every split
place `w` with `w ∉ S` and `w.conjPlace ∉ S`. -/
def IsSphericalOff (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (S : Set (HeightOneSpectrum (𝓞 E))) (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    (∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ, ρ g v = v) ∧
    ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w),
      w ∉ S → w.conjPlace ∉ S → ρ.HasSplitHeckePolynomialAt w hw v (P w)

section HasSplitHeckePolynomialAt

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W} {P P' : A[X]}

/-- Characterization of `HasSplitHeckePolynomialAt`. -/
@[grind =]
theorem hasSplitHeckePolynomialAt_iff :
    ρ.HasSplitHeckePolynomialAt w hw v P ↔
      v ∈ ρ.splitSphericalVectors w hw ∧
        ∃ t : Fin (n + 1) → A,
          P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
          ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v :=
  Iff.rfl

/-- Constructor for `HasSplitHeckePolynomialAt` from a spherical eigenvector and its eigenvalues. -/
theorem hasSplitHeckePolynomialAt_glnHeckePolynomial (h_sph : v ∈ ρ.splitSphericalVectors w hw)
    {t : Fin (n + 1) → A} (ht : ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v) :
    ρ.HasSplitHeckePolynomialAt w hw v
      (TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t) :=
  ⟨h_sph, t, rfl, ht⟩

/-- A vector with a Hecke polynomial at `w` is spherical at `w`. -/
theorem HasSplitHeckePolynomialAt.mem_splitSphericalVectors
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : v ∈ ρ.splitSphericalVectors w hw :=
  hP.left

/-- A vector with Hecke polynomial `P` at `w` has a witnessing sequence of eigenvalues. -/
theorem HasSplitHeckePolynomialAt.exists_eigenvalues
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ∃ t : Fin (n + 1) → A,
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v :=
  hP.right

/-- If `a ↦ a • v` is injective and `v` has Hecke polynomial `P` at `w`, then `P` arises from a
sequence of eigenvalues with `t 0 = 1`. -/
theorem HasSplitHeckePolynomialAt.exists_eigenvalues_zero_eq_one
    (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ∃ t : Fin (n + 1) → A, t 0 = 1 ∧
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨t, hv ?_, rfl, ht⟩
  have h0 := ht 0
  rw [Fin.val_zero, splitHeckeOperator_zero_apply hw h_sph] at h0
  dsimp only
  rw [← h0, one_smul]

/-- Each coefficient `P.coeff (n - j)` acts on `v` as
`(-1)^j * q_w^{j(j-1)/2}` times `T_{w,j} v`. -/
theorem HasSplitHeckePolynomialAt.coeff_smul (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (j : Fin (n + 1)) :
    P.coeff (n - j) • v =
      ((-1) ^ (j : ℕ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ (j : ℕ).choose 2) •
        ρ.splitHeckeOperator w hw j v := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rw [TauCeti.coeff_glnHeckePolynomial, ht j, mul_smul]

/-- If `a ↦ a • v` is injective, any Hecke polynomial of `v` at `w` is monic. -/
theorem HasSplitHeckePolynomialAt.monic (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : P.Monic := by
  obtain ⟨_, ht0, rfl, _⟩ := hP.exists_eigenvalues_zero_eq_one hv
  exact TauCeti.monic_glnHeckePolynomial ht0

/-- If `A` is nontrivial and `a ↦ a • v` is injective, any Hecke polynomial of `v` at `w` has
degree `n`. -/
theorem HasSplitHeckePolynomialAt.natDegree_eq [Nontrivial A]
    (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : P.natDegree = n := by
  obtain ⟨_, ht0, rfl, _⟩ := hP.exists_eigenvalues_zero_eq_one hv
  exact TauCeti.natDegree_glnHeckePolynomial (by rw [ht0]; exact one_ne_zero)

/-- If `a ↦ a • v` is injective, a vector has at most one Hecke polynomial at a split place `w`. -/
theorem HasSplitHeckePolynomialAt.unique (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (hP' : ρ.HasSplitHeckePolynomialAt w hw v P') :
    P = P' := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rcases hP' with ⟨_, t', rfl, ht'⟩
  congr 1
  ext j
  exact hv ((ht j).symm.trans (ht' j))

/-- Scaling a vector preserves its split-place Hecke polynomial. -/
theorem HasSplitHeckePolynomialAt.smul (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (c : A) :
    ρ.HasSplitHeckePolynomialAt w hw (c • v) P := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨(ρ.splitSphericalVectors w hw).smul_mem c h_sph, t, rfl, fun j ↦ ?_⟩
  rw [map_smul, ht j, smul_comm]

/-- A `σ`-semilinear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` sends a vector with Hecke
polynomial `P` at `w` to a vector with Hecke polynomial `P.map σ` at `w`. -/
theorem HasSplitHeckePolynomialAt.map_semilinear {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
    (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ρ'.HasSplitHeckePolynomialAt w hw (L v) (P.map σ) := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨map_mem_splitSphericalVectors_semilinear hw L hL h_sph, fun j ↦ σ (t j), ?_, fun j ↦ ?_⟩
  · rw [map_glnHeckePolynomial, map_natCast]
  · rw [← map_splitHeckeOperator_apply_semilinear hw L hL j v, ht j, LinearMap.map_smulₛₗ]

/-- A linear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` preserves `HasSplitHeckePolynomialAt`. -/
theorem HasSplitHeckePolynomialAt.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : ρ'.HasSplitHeckePolynomialAt w hw (L v) P := by
  simpa using hP.map_semilinear L hL

/-- An injective linear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` reflects
`HasSplitHeckePolynomialAt`: if `L v` has Hecke polynomial `P` at `w`, so has `v`. -/
theorem HasSplitHeckePolynomialAt.of_map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL_inj : Function.Injective L)
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ'.HasSplitHeckePolynomialAt w hw (L v) P) : ρ.HasSplitHeckePolynomialAt w hw v P := by
  obtain ⟨hsph, t, rfl, ht⟩ := hP
  refine ⟨?_, t, rfl, fun j ↦ hL_inj ?_⟩
  · rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at hsph ⊢
    exact fun k ↦ hL_inj (by simpa [hL] using hsph k)
  · rw [map_splitHeckeOperator_apply hw L hL j v, ht j, map_smul]

/-- Elements of `G_f` trivial at `w` and `w.conjPlace` preserve `HasSplitHeckePolynomialAt`. -/
theorem HasSplitHeckePolynomialAt.apply_of_mem_supportedOn
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) : ρ.HasSplitHeckePolynomialAt w hw (ρ g v) P :=
  hP.map (ρ g) (apply_ofSplitPlace_comm hw hg)

end HasSplitHeckePolynomialAt

section IsSplitHeckeEigenform

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {v : W} {P P' : HeightOneSpectrum (𝓞 E) → A[X]}

/-- Characterization of `IsSplitHeckeEigenform`. -/
@[grind =]
theorem isSplitHeckeEigenform_iff :
    ρ.IsSplitHeckeEigenform v P ↔
      v ≠ 0 ∧
        ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
          (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
            ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  Iff.rfl

/-- A split Hecke eigenform is nonzero. -/
theorem IsSplitHeckeEigenform.ne_zero (hP : ρ.IsSplitHeckeEigenform v P) : v ≠ 0 :=
  hP.left

/-- Cofinitely many prime-norm places of a split Hecke eigenform are split with Hecke polynomial
`P w`. -/
theorem IsSplitHeckeEigenform.eventually (hP : ρ.IsSplitHeckeEigenform v P) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
        ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  hP.right

/-- If `a ↦ a • v` is injective, any two Hecke polynomial systems for the same split Hecke
eigenform agree at all but finitely many prime-norm places. -/
theorem IsSplitHeckeEigenform.eventually_eq (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.IsSplitHeckeEigenform v P) (hP' : ρ.IsSplitHeckeEigenform v P') :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime → P w = P' w := by
  filter_upwards [hP.eventually, hP'.eventually] with w hw hw' hq
  obtain ⟨hsplit, hPw⟩ := hw hq
  obtain ⟨_, hP'w⟩ := hw' hq
  exact hPw.unique hv hP'w

/-- A linear map intertwining `ρ` and `ρ'` preserves `IsSplitHeckeEigenform` whenever it does not
annihilate `v`. -/
theorem IsSplitHeckeEigenform.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'}
    (L : W →ₗ[A] W') (hLv : L v ≠ 0)
    (hL : ∀ (g : finiteAdelicUnitaryGroup E (Fin n)) (y : W), L (ρ g y) = ρ' g (L y))
    (hP : ρ.IsSplitHeckeEigenform v P) : ρ'.IsSplitHeckeEigenform (L v) P :=
  isSplitHeckeEigenform_iff.2 ⟨hLv,
    hP.eventually.mono fun _ hw hp ↦
      let ⟨hsplit, hQ⟩ := hw hp
      ⟨hsplit, hQ.map L fun _ ↦ hL _⟩⟩

/-- An injective linear map intertwining `ρ` and `ρ'` reflects `IsSplitHeckeEigenform`: if `L v`
is a split Hecke eigenform for `P`, so is `v`. -/
theorem IsSplitHeckeEigenform.of_map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'}
    (L : W →ₗ[A] W') (hL_inj : Function.Injective L)
    (hL : ∀ (g : finiteAdelicUnitaryGroup E (Fin n)) (y : W), L (ρ g y) = ρ' g (L y))
    (hP : ρ'.IsSplitHeckeEigenform (L v) P) : ρ.IsSplitHeckeEigenform v P :=
  isSplitHeckeEigenform_iff.2 ⟨fun h ↦ hP.ne_zero (by rw [h, map_zero]),
    hP.eventually.mono fun _ hw hp ↦
      let ⟨hsplit, hQ⟩ := hw hp
      ⟨hsplit, hQ.of_map L hL_inj fun _ ↦ hL _⟩⟩

/-- A vector of a subrepresentation `U` of `ρ` is a split Hecke eigenform for `P` in `U` exactly
when it is in `ρ`. -/
theorem _root_.Subrepresentation.isSplitHeckeEigenform_toRepresentation_iff
    (U : Subrepresentation ρ) {u : U.toSubmodule} :
    U.toRepresentation.IsSplitHeckeEigenform u P ↔ ρ.IsSplitHeckeEigenform u.val P :=
  ⟨fun h ↦ h.map (ρ := U.toRepresentation) U.toSubmodule.subtype
      (fun h0 ↦ h.ne_zero (Subtype.ext h0)) U.coe_toRepresentation_apply,
    .of_map U.toSubmodule.subtype Subtype.val_injective U.coe_toRepresentation_apply⟩

end IsSplitHeckeEigenform

section IsSphericalOff

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {S S' : Set (HeightOneSpectrum (𝓞 E))} {v : W} {P : HeightOneSpectrum (𝓞 E) → A[X]}

/-- Characterization of `IsSphericalOff`. -/
@[grind =]
theorem isSphericalOff_iff :
    ρ.IsSphericalOff S v P ↔
      v ≠ 0 ∧
        (∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ, ρ g v = v) ∧
        ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w),
          w ∉ S → w.conjPlace ∉ S → ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  Iff.rfl

/-- A vector spherical off `S` is nonzero. -/
theorem IsSphericalOff.ne_zero (hP : ρ.IsSphericalOff S v P) : v ≠ 0 :=
  hP.left

/-- A vector spherical off `S` is fixed by every element of `K₀` trivial on `S`. -/
theorem IsSphericalOff.apply_eq (hP : ρ.IsSphericalOff S v P)
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ) :
    ρ g v = v :=
  hP.right.left g hg

/-- A vector spherical off `S` has Hecke polynomial `P w` at every split place `w` with
`w ∉ S` and `w.conjPlace ∉ S`. -/
theorem IsSphericalOff.hasSplitHeckePolynomialAt (hP : ρ.IsSphericalOff S v P)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (hwS : w ∉ S)
    (hwcS : w.conjPlace ∉ S) : ρ.HasSplitHeckePolynomialAt w hw v (P w) :=
  hP.right.right w hw hwS hwcS

/-- Enlarging the set `S` of excluded places preserves `IsSphericalOff`. -/
theorem IsSphericalOff.mono (hS : S ⊆ S') (hP : ρ.IsSphericalOff S v P) :
    ρ.IsSphericalOff S' v P :=
  ⟨hP.ne_zero, fun _ hg ↦ hP.apply_eq ⟨hg.left, supportedOn_mono (Set.compl_subset_compl.mpr hS)
      hg.right⟩,
    fun _ hw hw' hwc' ↦ hP.hasSplitHeckePolynomialAt hw (fun h ↦ hw' (hS h))
      (fun h ↦ hwc' (hS h))⟩

/-- An injective linear map intertwining `ρ` and `ρ'` preserves `IsSphericalOff`. -/
theorem IsSphericalOff.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'}
    (L : W →ₗ[A] W') (hL_inj : Function.Injective L)
    (hL : ∀ (g : finiteAdelicUnitaryGroup E (Fin n)) (y : W), L (ρ g y) = ρ' g (L y))
    (hP : ρ.IsSphericalOff S v P) : ρ'.IsSphericalOff S (L v) P :=
  isSphericalOff_iff.2 ⟨fun h ↦ hP.ne_zero (hL_inj (h.trans (map_zero L).symm)),
    fun g hg ↦ by rw [← hL, hP.apply_eq hg],
    fun _ hw hwS hwcS ↦ (hP.hasSplitHeckePolynomialAt hw hwS hwcS).map L fun _ ↦ hL _⟩

/-- An injective linear map intertwining `ρ` and `ρ'` reflects `IsSphericalOff`: if `L v` is
spherical off `S` with Hecke polynomials `P`, so is `v`. -/
theorem IsSphericalOff.of_map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'}
    (L : W →ₗ[A] W') (hL_inj : Function.Injective L)
    (hL : ∀ (g : finiteAdelicUnitaryGroup E (Fin n)) (y : W), L (ρ g y) = ρ' g (L y))
    (hP : ρ'.IsSphericalOff S (L v) P) : ρ.IsSphericalOff S v P :=
  isSphericalOff_iff.2 ⟨fun h ↦ hP.ne_zero (by rw [h, map_zero]),
    fun g hg ↦ hL_inj (by rw [hL, hP.apply_eq hg]),
    fun _ hw hwS hwcS ↦ (hP.hasSplitHeckePolynomialAt hw hwS hwcS).of_map L hL_inj fun _ ↦ hL _⟩

/-- A vector of a subrepresentation `U` of `ρ` is spherical off `S` with Hecke polynomials `P` in
`U` exactly when it is in `ρ`. -/
theorem _root_.Subrepresentation.isSphericalOff_toRepresentation_iff (U : Subrepresentation ρ)
    {u : U.toSubmodule} : U.toRepresentation.IsSphericalOff S u P ↔ ρ.IsSphericalOff S u.val P :=
  ⟨.map U.toSubmodule.subtype Subtype.val_injective U.coe_toRepresentation_apply,
    .of_map U.toSubmodule.subtype Subtype.val_injective U.coe_toRepresentation_apply⟩

/-- A vector spherical off a finite set `S` with Hecke polynomials `P` is a split Hecke eigenform
for `P`. -/
theorem IsSphericalOff.isSplitHeckeEigenform (hS : S.Finite) (hv : ρ.IsSphericalOff S v P) :
    ρ.IsSplitHeckeEigenform v P := by
  refine isSplitHeckeEigenform_iff.mpr ⟨hv.ne_zero, ?_⟩
  filter_upwards [hS.union_preimage_conjPlace.compl_mem_cofinite,
    (TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E).compl_mem_cofinite]
    with w hw hsplit hq
  have hs : w.conjPlace ≠ w := fun heq ↦
    hsplit ⟨by rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply], heq⟩
  exact ⟨hs, hv.hasSplitHeckePolynomialAt hs (fun h ↦ hw (.inl h)) fun h ↦ hw (.inr h)⟩

end IsSphericalOff

end Representation
