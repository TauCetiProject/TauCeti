/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Lattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Module.Submodule.Union

/-!
# The character–cocharacter perfect pairing of a split torus

`TauCeti.Algebra.AlgebraicGroup.Cocharacter` builds, for the diagonalizable group `D(M)`, the
`ℤ`-valued character–cocharacter pairing `DiagonalizableGroup.pairing m ψ = (ψ m).toAdd`, whose
value is the exponent of the power endomorphism of `𝔾ₘ` that realizes it on points
(`charPoints_comp_cocharPoints`), and computes it in the rank-`1`
case `𝔾ₘ = D(Multiplicative ℤ)` as multiplication of integers (`pairing_ofAdd`). This file does
the arbitrary-rank case, the **split torus** `T = D(Multiplicative (σ →₀ ℤ))` of
`TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic`, whose character lattice is
`X*(T) = σ →₀ ℤ` (the free `ℤ`-module on `σ`).

* The **cocharacter lattice** `X_*(T)` is identified with `σ → ℤ` by `SplitTorus.cocharEquiv`,
  reading a cocharacter `ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ` off on the standard
  generators; this is `TauCeti.freeAbelianCharEquiv` composed with `Multiplicative.toAdd`.
* The **pairing is the dot product**: `SplitTorus.pairing_ofAdd_eq` computes
  `⟨ofAdd m, ψ⟩ = ∑ᵢ mᵢ · cocharEquiv ψ i`, so that `X*(T) × X_*(T) → ℤ` is the canonical
  evaluation pairing between `σ →₀ ℤ` and `σ → ℤ`. It is realized on the group as the
  corresponding power endomorphism of `𝔾ₘ` (`SplitTorus.charPoints_comp_cocharPoints_ofAdd`).
* The pairing is **non-degenerate** in each slot for arbitrary `σ`:
  `SplitTorus.eq_zero_of_forall_pairing_eq_zero` and
  `SplitTorus.eq_one_of_forall_pairing_eq_zero` — a character pairing to `0` against every
  cocharacter is trivial, and vice versa.
* For a **finite-rank** split torus (`Finite σ`) the pairing is genuinely **perfect**:
  `SplitTorus.instIsPerfPair` gives Mathlib's `LinearMap.IsPerfPair` for the dot-product
  bilinear map `SplitTorus.dotPairing`, i.e. both induced maps to the `ℤ`-duals are
  isomorphisms. Transported along the bundled identification `SplitTorus.cocharAddEquiv` of the
  cocharacter lattice with `σ → ℤ`, this is `SplitTorus.latticePairing`, the perfect pairing
  between the genuine character lattice `X*(T) = σ →₀ ℤ` and cocharacter lattice
  `X_*(T) = Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`. We prove perfectness only
  in finite rank, the case relevant to root data.
* For a finite-rank split torus over a field `k`, the pairing agrees with the geometric
  character–cocharacter pairing of `MultiplicativeTypeCommHopfAlgCat`:
  `SplitTorus.toTorusCommHopfAlgCat` and `SplitTorus.toMultiplicativeTypeCommHopfAlgCat` bundle the
  coordinate Hopf algebra of the standard split torus in `TorusCommHopfAlgCat k` and
  `MultiplicativeTypeCommHopfAlgCat k` (the categories of torus and multiplicative-type coordinate
  Hopf algebras), `SplitTorus.cocharacterLatticeEquiv` identifies its geometric cocharacter
  lattice with the lattice of genuine cocharacters (through the coordinate form
  `SplitTorus.cocharacterLatticeCoordEquiv`), and
  `SplitTorus.characterCocharacterPairing_eq_latticePairing` compares the geometric pairing with
  `latticePairing` along `SplitTorus.characterLatticeEquiv` and
  `SplitTorus.cocharacterLatticeEquiv`. The absolute Galois group acts trivially on this
  cocharacter lattice
  (`SplitTorus.cocharacterGaloisRepresentation_apply_eq_self`).

This extends the rank-`1` pairing of `DiagonalizableGroup.pairing_ofAdd` to the finite-rank split
torus.

## Main declarations

* `TauCeti.SplitTorus.cocharEquiv`: the identification of the cocharacter lattice `X_*(T)` of
  the rank-`σ` split torus with `σ → ℤ`, and `TauCeti.SplitTorus.cocharAddEquiv` its bundled
  additive form `Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃+ (σ → ℤ)`.
* `TauCeti.SplitTorus.pairing_ofAdd_eq`: the character–cocharacter pairing is the dot product
  `⟨ofAdd m, ψ⟩ = ∑ᵢ mᵢ · cocharEquiv ψ i`; in finite rank, the pairing with the cocharacter
  of coordinates `c` is `∑ᵢ mᵢ cᵢ` (`TauCeti.SplitTorus.pairing_ofAdd_cocharEquiv_symm`).
* `TauCeti.SplitTorus.charPoints_comp_cocharPoints_ofAdd`: the dot-product pairing is realized
  on points as the corresponding power endomorphism of `𝔾ₘ`.
* `TauCeti.SplitTorus.eq_zero_of_forall_pairing_eq_zero`,
  `TauCeti.SplitTorus.eq_one_of_forall_pairing_eq_zero`: the pairing is non-degenerate in each
  slot, for arbitrary `σ`.
* `TauCeti.SplitTorus.exists_forall_pairing_ne_zero`: a finite set of nontrivial characters
  admits a cocharacter that is regular for it, i.e. that pairs to `0` with none of them. By
  `TauCeti.SplitTorus.exists_forall_pairing_ne_zero_and_nonneg` it can be chosen to pair to a
  negative integer with every member that does so with a given cocharacter.
* `TauCeti.SplitTorus.dotPairing`: the pairing as a `ℤ`-bilinear map between `X*(T) = σ →₀ ℤ`
  and the coordinate model `σ → ℤ`, with `TauCeti.SplitTorus.instIsPerfPair` proving it perfect
  (`LinearMap.IsPerfPair`) for a finite-rank split torus (`Finite σ`).
* `TauCeti.SplitTorus.latticePairing`: the same pairing between `X*(T)` and the genuine
  cocharacter lattice `Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`, perfect in
  finite rank (`instLatticePairingIsPerfPair`).
* `TauCeti.SplitTorus.toTorusCommHopfAlgCat`,
  `TauCeti.SplitTorus.toMultiplicativeTypeCommHopfAlgCat`: the coordinate Hopf algebra of the
  standard split torus, bundled in `TorusCommHopfAlgCat k`, respectively
  `MultiplicativeTypeCommHopfAlgCat k`.
* `TauCeti.SplitTorus.cocharacterLatticeCoordEquiv`, `TauCeti.SplitTorus.cocharacterLatticeEquiv`:
  the geometric cocharacter lattice of the standard split torus in coordinates `σ → ℤ`, and as
  the lattice of genuine cocharacters.
* `TauCeti.SplitTorus.cocharAddEquiv_cocharacterLatticeEquiv_apply`: the coordinates of a
  cocharacter under this identification are obtained by applying the functional to the standard
  characters.
* `TauCeti.SplitTorus.characterCocharacterPairing_eq_latticePairing`: the geometric
  character–cocharacter pairing agrees with `latticePairing` along
  `SplitTorus.characterLatticeEquiv` and `SplitTorus.cocharacterLatticeEquiv`.
* `TauCeti.SplitTorus.cocharacterGaloisRepresentation_apply_eq_self`: the absolute Galois
  group acts trivially on the cocharacter lattice of a standard split torus.

## References

The abstract diagonalizable-group character–cocharacter pairing is Tau Ceti's
`TauCeti.Algebra.AlgebraicGroup.Cocharacter`, and the free-abelian-group character
identification `TauCeti.freeAbelianCharEquiv` is `TauCeti.Algebra.Group.FreeAbelianCharacter`.
The dot-product form reuses Mathlib's `Finsupp.linearCombination` and the additive/multiplicative
type-tag adjunction `AddMonoidHom.toMultiplicative`; the bilinear packaging `dotPairing` and its
perfectness use Mathlib's free-forgetful adjunction `Finsupp.llift` and `LinearMap.IsPerfPair`.
-/

public section

namespace TauCeti

namespace SplitTorus

universe u v w

variable {σ : Type w}

/-- The **cocharacter lattice `X_*(T)`** of the rank-`σ` split torus
`T = D(Multiplicative (σ →₀ ℤ))`, identified with `σ → ℤ`. A cocharacter
`ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ` is read off on the standard generators
`ofAdd (single i 1)`, its coordinate at `i` being `(ψ (ofAdd (single i 1))).toAdd`. This is
`TauCeti.freeAbelianCharEquiv` (with target `Multiplicative ℤ`) followed by `Multiplicative.toAdd`
in each coordinate. -/
noncomputable def cocharEquiv :
    (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃ (σ → ℤ) :=
  freeAbelianCharEquiv.toEquiv.trans (Equiv.piCongrRight fun _ => Multiplicative.toAdd)

/-- The `i`-th coordinate of a cocharacter is its value on the standard generator
`ofAdd (single i 1)`, read as an integer through `Multiplicative.toAdd`. -/
@[simp]
theorem cocharEquiv_apply (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    cocharEquiv ψ i = (ψ (Multiplicative.ofAdd (Finsupp.single i 1))).toAdd := by
  simp [cocharEquiv, Equiv.piCongrRight_apply]

/-- The coordinate evaluation cocharacter corresponds to the standard coordinate vector. -/
@[simp]
theorem cocharEquiv_applyAddHom [DecidableEq σ] (i : σ) :
    cocharEquiv (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative =
      (Pi.single i 1 : σ → ℤ) := by
  ext j
  simp [cocharEquiv_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Reading off cocharacter coordinates is additive: the trivial cocharacter has zero
coordinates. -/
@[simp]
theorem cocharEquiv_one : cocharEquiv (1 : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) = 0 := by
  ext i
  simp

/-- Reading off cocharacter coordinates is additive: the product of cocharacters (the group
operation on the cocharacter lattice) corresponds to pointwise addition of coordinates. -/
@[simp]
theorem cocharEquiv_mul (ψ φ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    cocharEquiv (ψ * φ) = cocharEquiv ψ + cocharEquiv φ := by
  ext i
  simp [mul_apply, toAdd_mul]

/-- The **cocharacter lattice `X_*(T)`** as a `ℤ`-module, bundled: the additive form of
`cocharEquiv`, identifying `Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)` (the
cocharacter group with its natural additive structure) with `σ → ℤ` as an `AddEquiv`. This
carries the algebraic compatibility that `cocharEquiv` reads off pointwise (`cocharEquiv_one`,
`cocharEquiv_mul`), so it transports the natural `ℤ`-module structure. -/
noncomputable def cocharAddEquiv :
    Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃+ (σ → ℤ) :=
  (MulEquiv.toAdditive freeAbelianCharEquiv).trans <|
    (AddEquiv.funAdditive σ (Multiplicative ℤ)).trans <|
      AddEquiv.piCongrRight fun _ => AddEquiv.additiveMultiplicative ℤ

/-- `cocharAddEquiv` agrees coordinatewise with the unbundled `cocharEquiv`. -/
@[simp]
theorem cocharAddEquiv_apply (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    cocharAddEquiv (Additive.ofMul ψ) i = cocharEquiv ψ i := by
  simp [cocharAddEquiv, cocharEquiv]

/-- **The split-torus character–cocharacter pairing is the dot product.** For a character
`ofAdd m` of `T` (`m : σ →₀ ℤ = X*(T)`) and a cocharacter `ψ` (with coordinates
`cocharEquiv ψ : σ → ℤ = X_*(T)`), the pairing `⟨ofAdd m, ψ⟩` of
`TauCeti.Algebra.AlgebraicGroup.Cocharacter` is `∑ᵢ mᵢ · cocharEquiv ψ i`. This is the
canonical evaluation pairing between the free `ℤ`-module `σ →₀ ℤ` and its dual `σ → ℤ`,
extending the rank-`1` `DiagonalizableGroup.pairing_ofAdd` to arbitrary rank. -/
theorem pairing_ofAdd_eq (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (m : σ →₀ ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ =
      m.sum fun i c => c * cocharEquiv ψ i := by
  -- Extend `ψ` off the standard generators via the free-abelian universal property
  -- `freeAbelianCharEquiv`, then read `toAdd` of the resulting product of powers as a sum.
  rw [DiagonalizableGroup.pairing_def]
  conv_lhs => rw [← freeAbelianCharEquiv.symm_apply_apply ψ, freeAbelianCharEquiv_symm_apply_ofAdd]
  rw [Finsupp.prod, Finsupp.sum, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toAdd_zpow, cocharEquiv_apply, freeAbelianCharEquiv_apply, smul_eq_mul]

/-- For a finite-rank split torus, the pairing of the character `ofAdd m` with the cocharacter
of coordinates `c : σ → ℤ` is the dot product `∑ᵢ mᵢ cᵢ`. -/
theorem pairing_ofAdd_cocharEquiv_symm [Fintype σ] (m : σ →₀ ℤ) (c : σ → ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) (cocharEquiv.symm c) =
      ∑ i, m i * c i := by
  rw [pairing_ofAdd_eq, Equiv.apply_symm_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]

/-- **The split-torus character–cocharacter pairing as a `ℤ`-bilinear map.** On the character
lattice `X*(T) = σ →₀ ℤ` and the cocharacter lattice `X_*(T) = σ → ℤ` (via `cocharEquiv`) the
pairing is the evaluation/dot product `⟨m, v⟩ = ∑ᵢ mᵢ vᵢ`, packaged from Mathlib's
`Finsupp.llift`. It agrees with the character–cocharacter pairing of
`TauCeti.Algebra.AlgebraicGroup.Cocharacter` through `cocharEquiv` (`pairing_eq_dotPairing`). -/
noncomputable def dotPairing : (σ →₀ ℤ) →ₗ[ℤ] (σ → ℤ) →ₗ[ℤ] ℤ :=
  (Finsupp.llift ℤ ℤ ℤ σ).toLinearMap.flip

/-- The dot-product pairing of a finitely supported `m` with a function `v` is the finite sum
`∑ᵢ mᵢ vᵢ` over the support of `m`. -/
@[simp]
theorem dotPairing_apply (m : σ →₀ ℤ) (v : σ → ℤ) :
    dotPairing m v = m.sum fun i c => c * v i := by
  simp only [dotPairing, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, Finsupp.llift_apply,
    Finsupp.lift_apply, smul_eq_mul]

/-- The dot-product pairing of `m` with the coordinate vector `Pi.single i n` is `mᵢ n`. -/
theorem dotPairing_single [DecidableEq σ] (m : σ →₀ ℤ) (i : σ) (n : ℤ) :
    dotPairing m (Pi.single i n) = m i * n := by
  simp +contextual [Pi.single_apply]

/-- **The dot-product pairing computes the character–cocharacter pairing.** For a character
`ofAdd m` and a cocharacter `ψ` (with coordinates `cocharEquiv ψ`), the pairing
`⟨ofAdd m, ψ⟩` of `TauCeti.Algebra.AlgebraicGroup.Cocharacter` is `dotPairing m (cocharEquiv ψ)`. -/
@[simp]
theorem pairing_eq_dotPairing (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (m : σ →₀ ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = dotPairing m (cocharEquiv ψ) := by
  rw [pairing_ofAdd_eq, dotPairing_apply]

/-- The cocharacter that `dotPairing` assigns to `v : σ → ℤ` has the coordinates `v`. -/
@[simp]
theorem cocharEquiv_coweightCocharacter_dotPairing (v : σ → ℤ) :
    cocharEquiv (dotPairing.coweightCocharacter v) = v := by
  funext i
  simp

/-- **The split-torus character–cocharacter pairing is perfect (finite rank).** For a
finite-rank split torus (`Finite σ`), the dot-product pairing `dotPairing` between the character
lattice `X*(T) = σ →₀ ℤ` and the cocharacter lattice `X_*(T) = σ → ℤ` is a perfect pairing in the
sense of Mathlib's `LinearMap.IsPerfPair`: both induced maps to the `ℤ`-duals are isomorphisms.
This is the split-torus perfect pairing that is the input to root data. (For arbitrary `σ` the
pairing stays non-degenerate in each slot — `eq_zero_of_forall_pairing_eq_zero`,
`eq_one_of_forall_pairing_eq_zero` — while perfectness is proved only in finite rank.) -/
instance instIsPerfPair [Finite σ] : (dotPairing (σ := σ)).IsPerfPair := by
  -- `dotPairing` is the flip of the linear equivalence `Finsupp.llift`, so it is perfect by
  -- Mathlib's `LinearEquiv.instIsPerfPair` (for the reflexive finite free module `σ →₀ ℤ`) and
  -- `LinearMap.flip.instIsPerfPair`.
  unfold dotPairing
  infer_instance

/-- **The split-torus character–cocharacter pairing on the genuine lattices.** The dot-product
pairing `dotPairing`, with its coordinate model `σ → ℤ` of the cocharacter lattice transported
back along `cocharAddEquiv` to the genuine cocharacter lattice
`X_*(T) = Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`. On a cocharacter `ψ` it is
still `⟨ofAdd m, ψ⟩ = ∑ᵢ mᵢ · cocharEquiv ψ i` (`latticePairing_ofMul`). -/
noncomputable def latticePairing :
    (σ →₀ ℤ) →ₗ[ℤ]
      Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) →ₗ[ℤ] ℤ :=
  dotPairing.compl₁₂ (LinearEquiv.refl ℤ (σ →₀ ℤ)).toLinearMap
    cocharAddEquiv.toIntLinearEquiv.toLinearMap

/-- `latticePairing` evaluated on a cocharacter is the character–cocharacter pairing, the dot
product `⟨ofAdd m, ψ⟩ = ∑ᵢ mᵢ · cocharEquiv ψ i`. -/
@[simp]
theorem latticePairing_ofMul (m : σ →₀ ℤ)
    (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    latticePairing m (Additive.ofMul ψ) =
      DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ := by
  rw [pairing_ofAdd_eq]
  simp [latticePairing]

/-- **The split-torus character–cocharacter pairing is perfect (finite rank), on the genuine
cocharacter lattice.** For a finite-rank split torus (`Finite σ`), `latticePairing` between the
character lattice `X*(T) = σ →₀ ℤ` and the genuine cocharacter lattice
`X_*(T) = Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)` is a perfect pairing in the
sense of Mathlib's `LinearMap.IsPerfPair`, transported from `instIsPerfPair` along
`cocharAddEquiv`. -/
instance instLatticePairingIsPerfPair [Finite σ] : (latticePairing (σ := σ)).IsPerfPair := by
  unfold latticePairing
  infer_instance

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **The dot-product pairing is realized on points as a power endomorphism of `𝔾ₘ`.**
Composing the character `ofAdd m` after the cocharacter `ψ` is the power endomorphism of `𝔾ₘ`
with exponent the dot product `∑ᵢ mᵢ · cocharEquiv ψ i`, so on points it raises a unit to that
power. This is the split-torus instance of `DiagonalizableGroup.charPoints_comp_cocharPoints`. -/
theorem charPoints_comp_cocharPoints_ofAdd
    (m : σ →₀ ℤ) (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    (DiagonalizableGroup.charPoints (R := R) (A := A) (Multiplicative.ofAdd m)).comp
        (DiagonalizableGroup.cocharPoints ψ) =
      DiagonalizableGroup.powEnd (m.sum fun i c => c * cocharEquiv ψ i) := by
  rw [DiagonalizableGroup.charPoints_comp_cocharPoints, pairing_ofAdd_eq]

/-- **Left non-degeneracy of the split-torus pairing.** A character `ofAdd m` pairing to `0`
against every cocharacter is trivial: `m = 0`. This holds for arbitrary `σ`; for finite `σ` the
pairing is moreover perfect (`instIsPerfPair`). -/
theorem eq_zero_of_forall_pairing_eq_zero {m : σ →₀ ℤ}
    (h : ∀ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ,
      DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = 0) :
    m = 0 := by
  ext j
  -- Pair against the coordinate cocharacter `m ↦ ofAdd (m j)`.
  have hj := h (AddMonoidHom.toMultiplicative (FunLike.evalAddMonoidHom (σ →₀ ℤ) j))
  rw [DiagonalizableGroup.pairing_def] at hj
  simpa [AddMonoidHom.coe_toMultiplicative] using hj

/-- **Regular cocharacters exist**: some cocharacter of a split torus pairs to a nonzero integer
with every member of a finite set of nontrivial characters. -/
theorem exists_forall_pairing_ne_zero {s : Set (Multiplicative (σ →₀ ℤ))}
    (hs : s.Finite) (h₁ : 1 ∉ s) :
    ∃ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ,
      ∀ χ ∈ s, DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  let := hs.to_subtype
  let f (χ : s) : Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) →+ ℤ := {
    toFun ψ := DiagonalizableGroup.pairing (χ : Multiplicative (σ →₀ ℤ)) ψ.toMul
    map_zero' := DiagonalizableGroup.pairing_one_right (χ : Multiplicative (σ →₀ ℤ))
    map_add' ψ φ :=
      DiagonalizableGroup.pairing_mul_right (χ : Multiplicative (σ →₀ ℤ)) ψ.toMul φ.toMul }
  have hf (χ : s) : f χ ≠ 0 := by
    intro h
    have hχ : (χ : Multiplicative (σ →₀ ℤ)) = 1 :=
      Multiplicative.toAdd.injective (eq_zero_of_forall_pairing_eq_zero fun φ ↦
        DFunLike.congr_fun h (Additive.ofMul φ))
    exact h₁ (hχ ▸ χ.property)
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_forall_apply_ne_zero f hf
  exact ⟨ψ.toMul, fun χ hχ ↦ hψ ⟨χ, hχ⟩⟩

/-- **Regular cocharacters exist near any cocharacter.** For a finite set `s` of nontrivial
characters and a cocharacter `ψ` of a split torus, there is a cocharacter `φ` that pairs to `0` with
no element of `s`, and that pairs to a negative integer with every element of `s` that does so
with `ψ`. -/
theorem exists_forall_pairing_ne_zero_and_nonneg
    {s : Set (Multiplicative (σ →₀ ℤ))} (hs : s.Finite) (h₁ : 1 ∉ s)
    (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    ∃ φ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ, ∀ χ ∈ s,
      DiagonalizableGroup.pairing χ φ ≠ 0 ∧
        (0 ≤ DiagonalizableGroup.pairing χ φ → 0 ≤ DiagonalizableGroup.pairing χ ψ) := by
  obtain ⟨φ, hφ⟩ := exists_forall_pairing_ne_zero hs h₁
  obtain ⟨n, hn⟩ := (hs.image fun χ ↦ |DiagonalizableGroup.pairing χ φ|).bddAbove
  refine ⟨ψ ^ (n + 1) * φ, fun χ hχ ↦ ?_⟩
  have h : |DiagonalizableGroup.pairing χ φ| ≤ n := hn ⟨χ, hχ, rfl⟩
  have h0 := hφ χ hχ
  rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
  generalize DiagonalizableGroup.pairing χ φ = a at h h0
  generalize DiagonalizableGroup.pairing χ ψ = b
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have : (n + 1) * b + a < 0 := by nlinarith
    exact ⟨this.ne, fun h ↦ absurd h this.not_ge⟩
  · simpa using h0
  · exact ⟨by nlinarith, fun _ ↦ hb.le⟩

/-- **Right non-degeneracy of the split-torus pairing.** A cocharacter `ψ` pairing to `0`
against every character is trivial: `ψ = 1`. This holds for arbitrary `σ`; for finite `σ` the
pairing is moreover perfect (`instIsPerfPair`). -/
theorem eq_one_of_forall_pairing_eq_zero {ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ}
    (h : ∀ m : σ →₀ ℤ, DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = 0) :
    ψ = 1 := by
  refine freeAbelianCharEquiv.injective ?_
  ext j
  rw [freeAbelianCharEquiv_apply, map_one, Pi.one_apply]
  have hj := h (Finsupp.single j 1)
  rw [DiagonalizableGroup.pairing_def] at hj
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_one]
  exact hj

/-- The coordinate Hopf algebra of the standard rank-`σ` split torus, bundled in
`TorusCommHopfAlgCat k`, the category of torus coordinate Hopf algebras. -/
noncomputable abbrev toTorusCommHopfAlgCat
    (k : Type u) [Field k] (σ : Type u) [Finite σ] : TorusCommHopfAlgCat k :=
  ⟨DiagonalizableGroup.coordinateRing k (characterGroup σ),
    (splitTorus_coordinateRing k σ).torus k _⟩

/-- The coordinate Hopf algebra of the standard rank-`σ` split torus, bundled in
`MultiplicativeTypeCommHopfAlgCat k`, the category of multiplicative-type coordinate Hopf
algebras. -/
noncomputable abbrev toMultiplicativeTypeCommHopfAlgCat
    (k : Type u) [Field k] (σ : Type u) [Finite σ] : MultiplicativeTypeCommHopfAlgCat k :=
  TorusCommHopfAlgCat.toMultiplicativeTypeCommHopfAlgCat (toTorusCommHopfAlgCat k σ)

-- The `cocharacterLattice` abbreviation erases the property witness indexing the generic
-- transported instances, so instance search cannot reconstruct this specialized object.
/-- The transported additive group structure specialized to the standard split torus. -/
noncomputable local instance cocharacterLatticeAddCommGroup
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    AddCommGroup (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :=
  MultiplicativeTypeCommHopfAlgCat.instCocharacterLatticeAddCommGroup _

/-- The dual comparison for a standard split torus, expressed in coordinates `σ → ℤ`. -/
noncomputable def cocharacterLatticeCoordEquiv
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        (toMultiplicativeTypeCommHopfAlgCat k σ) ≃ₗ[ℤ] (σ → ℤ) :=
  (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat k σ)).trans <|
    (characterLatticeEquiv k σ).toIntLinearEquiv.symm.dualMap |>.trans
      (Finsupp.llift ℤ ℤ ℤ σ).symm

/-- The dual comparison for a standard split torus, expressed in its existing group of genuine
cocharacters `Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ`. -/
noncomputable def cocharacterLatticeEquiv
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        (toMultiplicativeTypeCommHopfAlgCat k σ) ≃ₗ[ℤ]
      Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :=
  (cocharacterLatticeCoordEquiv k σ).trans cocharAddEquiv.toIntLinearEquiv.symm

/-- Under the split-torus cocharacter equivalence, the usual cocharacter coordinates are
obtained by applying the functional to the corresponding standard characters. -/
@[simp]
theorem cocharAddEquiv_cocharacterLatticeEquiv_apply
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) (i : σ) :
    cocharAddEquiv (cocharacterLatticeEquiv k σ f) i =
      MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
        (toMultiplicativeTypeCommHopfAlgCat k σ) f
          ((characterLatticeEquiv k σ).symm (Finsupp.single i 1)) := by
  simp [cocharacterLatticeEquiv, cocharacterLatticeCoordEquiv, Finsupp.llift_symm_apply]

/-- For a standard split torus, the pairing transported through the comparison agrees with the
existing pairing on the explicit character and cocharacter lattices. -/
theorem characterCocharacterPairing_eq_latticePairing
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (x : CommHopfAlgCat.additiveCharacterGroup
      (DiagonalizableGroup.coordinateRing k (characterGroup σ)).obj)
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :
    MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
        (toMultiplicativeTypeCommHopfAlgCat k σ) x f =
      latticePairing (characterLatticeEquiv k σ x) (cocharacterLatticeEquiv k σ f) := by
  rw [MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_apply,
    ← ofMul_toMul (cocharacterLatticeEquiv k σ f), latticePairing_ofMul,
    pairing_eq_dotPairing, dotPairing_apply]
  simp_rw [← cocharAddEquiv_apply]
  simp only [ofMul_toMul, ← smul_eq_mul]
  rw [← Finsupp.lift_apply,
    ← Finsupp.llift_apply (M := ℤ) (R := ℤ) (X := σ) (S := ℤ)]
  simp [cocharacterLatticeEquiv, cocharacterLatticeCoordEquiv]

/-- The absolute-Galois representation on the geometric cocharacter lattice of a standard split
torus is trivial. -/
@[simp]
theorem cocharacterGaloisRepresentation_apply_eq_self
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (γ : Field.absoluteGaloisGroup k)
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :
    MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation
      (toMultiplicativeTypeCommHopfAlgCat k σ) γ f = f := by
  apply (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
    (toMultiplicativeTypeCommHopfAlgCat k σ)).injective
  ext x
  rw [MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation_apply_apply,
    smul_characterLattice_eq_self]

end SplitTorus

end TauCeti
