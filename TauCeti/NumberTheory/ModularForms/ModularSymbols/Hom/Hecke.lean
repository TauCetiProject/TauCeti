/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Basic
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets

/-!
# Hecke operators on modular symbols with values in a representation

Let `V` be an `R`-module with a right action `v ↦ v ∣ δ` of the monoid `Σ₀(N)` of integral matrices
`!![a, b; c, d]` with nonzero determinant, `N ∣ c` and `gcd(a, N) = 1`
(`HeckeRing.GL2.Sigma0 N`), recorded as a representation `act` of `Σ₀(N)ᵐᵒᵖ`. The **slash** of an
additive map `φ : Δ₀ → V` on the degree-zero divisors on the cusps by `δ ∈ Σ₀(N)` is
`(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ` acts on the divisors by Möbius transformations through
`Σ₀(N) → GL(2, ℚ)`. It is a right action: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`.

Let `ρ` be a representation of a subgroup `Γ ≤ Γ₀(N)` on `V`. The **action predicate**
`TauCeti.ModularSymbol.IsSlashExtension act ρ` asks that the right action restricts on `Γ` to the
right action underlying `ρ`, `v ∣ γ = ρ(γ⁻¹) v`. Then the modular symbols `Symb_Γ(V)`, the
additive maps with `φ(γ D) = ρ(γ) φ(D)`, are exactly the additive maps fixed by the slash of every
`γ ∈ Γ`, and the slash of a modular symbol by `δ` depends only on the right coset `Γ δ`.

So for a double coset `Γ g Γ = ⊔ᵢ Γ δᵢ` with `δᵢ ∈ Σ₀(N)`, the sum `∑ᵢ φ ∣ δᵢ` is independent of
the representatives chosen and is again a modular symbol: right multiplication by `γ ∈ Γ`
permutes the right cosets. At level `Γ₀(N)` and a prime `p`, the right cosets of
`Γ₀(N) diag(1, p) Γ₀(N)` are named by `!![1, b; 0, p]` for `0 ≤ b < p`, together with
`!![p, 0; 0, 1]` when `p ∤ N`, which gives the Hecke operators of Pollack–Stevens
`φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∤ N` and
`φ ∣ U_p = ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∣ N`. Both preserve `Symb_{Γ₀(N)}(V)`.

## Main definitions

* `TauCeti.ModularSymbol.slash act δ`: the slash `φ ↦ φ ∣ δ` by `δ ∈ Σ₀(N)` on additive maps
  `Δ₀ →+ V`.
* `TauCeti.ModularSymbol.IsSlashExtension act ρ`: the action predicate, `act(γ) = ρ(γ⁻¹)` on `Γ`.
* `TauCeti.ModularSymbol.slashSum act δ`: the sum `φ ↦ ∑ᵢ φ ∣ δᵢ` over a finite family in
  `Σ₀(N)`.
* `TauCeti.ModularSymbol.heckeU act q`: `U_q`, the sum over `!![1, b; 0, q]`, `0 ≤ b < q`.
* `TauCeti.ModularSymbol.heckeT act p`: `T_p`, which adds the term `!![p, 0; 0, 1]` to `U_p`
  when `p` is coprime to `N`. For every prime `p` it is the operator of the double coset
  `Γ₀(N) diag(1, p) Γ₀(N)`, and it equals `U_p` when `p ∣ N`.

## Main results

* `TauCeti.ModularSymbol.slash_one`, `TauCeti.ModularSymbol.slash_mul`: the slash is a right
  action.
* `TauCeti.ModularSymbol.mem_symb_iff_slash_eq`: for `Γ ≤ Γ₀(N)`, the modular symbols are the
  additive maps fixed by the slash of `Γ`.
* `TauCeti.ModularSymbol.slash_eq_of_rightCoset_eq`: on a modular symbol, the slash by `δ` depends
  only on the right coset `Γ δ`.
* `TauCeti.ModularSymbol.slashSum_eq_of_iUnion_eq`: two families naming the same right cosets
  without repetition have the same sum on modular symbols.
* `TauCeti.ModularSymbol.slashSum_mem_symb`: the sum over a set of representatives of the right
  cosets of a double coset `Γ g Γ` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.heckeT_mem_symb`, `TauCeti.ModularSymbol.heckeU_mem_symb`: `T_p` for every
  prime `p` and `U_q` for a prime `q ∣ N` preserve `Symb_{Γ₀(N)}(V)`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-! ### The slash action of `Σ₀(N)` -/

/-- **The slash of an additive map on `Δ₀` by `δ ∈ Σ₀(N)`**: `(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ`
acts on the degree-zero divisors by Möbius transformations through `Σ₀(N) → GL(2, ℚ)` and on `V`
through the right action `act`. -/
noncomputable def slash (δ : Sigma0 N) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) where
  toFun φ :=
    (act (op δ)).toAddMonoidHom.comp (φ.comp (degreeZeroGLRep ℤ (Sigma0.toGL N δ)).toAddMonoidHom)
  map_add' φ ψ := by
    ext D
    simp
  map_smul' a φ := by
    ext D
    simp

/-- The value of `φ ∣ δ` at a divisor `D`. -/
@[simp]
theorem slash_apply (δ : Sigma0 N) (φ : degreeZero ℤ →+ V) (D : degreeZero ℤ) :
    slash act δ φ D = act (op δ) (φ (degreeZeroGLRep ℤ (Sigma0.toGL N δ) D)) :=
  (rfl)

/-- The identity matrix slashes trivially. -/
@[simp]
theorem slash_one : slash act 1 = LinearMap.id := by
  ext φ D
  simp

/-- **The slash is a right action**: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`. -/
theorem slash_mul (δ ε : Sigma0 N) : slash act (δ * ε) = slash act ε ∘ₗ slash act δ := by
  ext φ D
  simp

/-! ### The action predicate -/

variable {Γ : Subgroup SL(2, ℤ)}

/-- **The action predicate**: the right action `act` of `Σ₀(N)` on `V` extends the representation
`ρ` of `Γ`, in the sense that `v ∣ γ = ρ(γ⁻¹) v` for every `γ ∈ Γ ∩ Γ₀(N)`. For `Γ ≤ Γ₀(N)` this is
the hypothesis under which the slash of `Σ₀(N)` acts on the `Γ`-modular symbols `Symb_Γ(V)`. -/
structure IsSlashExtension (ρ : Representation R Γ V) : Prop where
  /-- On `γ ∈ Γ ∩ Γ₀(N)`, the right action is `v ↦ ρ(γ⁻¹) v`. -/
  apply_gamma0ToSigma0 (γ : Gamma0 N) (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    act (op (gamma0ToSigma0 N γ)) = ρ (⟨γ, hγ⟩ : Γ)⁻¹

/-- With trivial coefficients, the trivial action of `Σ₀(N)` extends the trivial representation of
`Γ`. -/
theorem isSlashExtension_trivial :
    IsSlashExtension (Representation.trivial R (Sigma0 N)ᵐᵒᵖ V) (Representation.trivial R Γ V) :=
  ⟨fun _ _ ↦ by ext; simp [Representation.trivial_apply]⟩

variable {act} {ρ : Representation R Γ V}

/-- The action predicate passes to a subgroup `Γ' ≤ Γ`, with the restricted representation. -/
theorem IsSlashExtension.comp_inclusion (hact : IsSlashExtension act ρ) {Γ' : Subgroup SL(2, ℤ)}
    (h : Γ' ≤ Γ) : IsSlashExtension act (ρ.comp (Subgroup.inclusion h)) :=
  ⟨fun γ hγ ↦ hact.apply_gamma0ToSigma0 γ (h hγ)⟩

/-- On a modular symbol, the slash by an element `γ` of `Γ ∩ Γ₀(N)` is trivial. -/
theorem slash_gamma0ToSigma0_eq_self (hact : IsSlashExtension act ρ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    slash act (gamma0ToSigma0 N γ) φ = φ := by
  ext D
  have h := apply_degreeZeroRep hφ ⟨γ, hγ⟩ D
  rw [degreeZeroRep_apply] at h
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, h, hact.apply_gamma0ToSigma0 γ hγ,
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- **The modular symbols are the additive maps fixed by the slash of `Γ`**: for `Γ ≤ Γ₀(N)` and
`act` extending `ρ`, `φ ∈ Symb_Γ(V)` if and only if `φ ∣ γ = φ` for every `γ ∈ Γ`. -/
theorem mem_symb_iff_slash_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ γ : Γ, slash act (gamma0ToSigma0 N (Subgroup.inclusion hΓ γ)) φ = φ := by
  refine ⟨fun hφ γ ↦ slash_gamma0ToSigma0_eq_self hact hφ γ.property, fun h ↦ mem_symb_iff.mpr ?_⟩
  intro γ D
  have hD := DFunLike.congr_fun (h γ) D
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, hact.apply_gamma0ToSigma0 _ γ.property] at hD
  rw [degreeZeroRep_apply, ← hD, ← mul_apply_eq_comp, ← map_mul]
  simp

/-- **On a modular symbol, the slash by `δ` depends only on the right coset `Γ δ`**: if
`Γ δ = Γ δ'` in `GL(2, ℚ)`, then `φ ∣ δ = φ ∣ δ'`. -/
theorem slash_eq_of_rightCoset_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slash act δ φ = slash act δ' φ := by
  obtain ⟨γ, hγ, hγδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  -- `δ' = γ δ` in `Σ₀(N)`, by injectivity of `Σ₀(N) → GL(2, ℚ)`.
  have hδ' : δ' = gamma0ToSigma0 N ⟨γ, hΓ hγ⟩ * δ := Sigma0.toGL_injective <| by
    rw [map_mul, Sigma0.toGL_gamma0ToSigma0, hγδ, inv_mul_cancel_right]
  rw [hδ', slash_mul, LinearMap.comp_apply, slash_gamma0ToSigma0_eq_self hact hφ (γ := ⟨γ, _⟩) hγ]

/-! ### Sums over right cosets -/

variable (act) in
/-- The sum `φ ↦ ∑ᵢ φ ∣ δᵢ` of the slashes by a finite family `δ` in `Σ₀(N)`. When the right cosets
`Γ δᵢ` are those of a double coset `Γ g Γ`, each named once, it is the Hecke operator of that
double coset on the modular symbols `Symb_Γ(V)` (`slashSum_mem_symb`), and it does not depend on
the representatives (`slashSum_eq_of_iUnion_eq`). -/
noncomputable def slashSum {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  ∑ i, slash act (δ i)

/-- The defining equation of `slashSum`. -/
theorem slashSum_def {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    slashSum act δ = ∑ i, slash act (δ i) :=
  (rfl)

/-- The value of `slashSum` on an additive map: `φ ↦ ∑ᵢ φ ∣ δᵢ`. -/
theorem slashSum_apply {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) (φ : degreeZero ℤ →+ V) :
    slashSum act δ φ = ∑ i, slash act (δ i) φ := by
  simp [slashSum]

/-- **The sum over right-coset representatives does not depend on the representatives**: two
families in `Σ₀(N)` whose right cosets are pairwise distinct and have the same union give the same
sum on every modular symbol. -/
theorem slashSum_eq_of_iUnion_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slashSum act δ φ = slashSum act δ' φ := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq h hδ hδ'
  rw [slashSum_apply, slashSum_apply]
  exact Fintype.sum_equiv e _ _ fun i ↦ slash_eq_of_rightCoset_eq hact hΓ hφ (he i).symm

/-- **The Hecke operator of a double coset preserves the modular symbols.** If `δ` is a finite
family in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset
`Γ g Γ` in `GL(2, ℚ)`, then `φ ↦ ∑ᵢ φ ∣ δᵢ` maps `Symb_Γ(V)` to itself. -/
theorem slashSum_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slashSum act δ φ ∈ symb ρ := by
  refine (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ ?_
  set c := gamma0ToSigma0 N (Subgroup.inclusion hΓ γ)
  have hc : Sigma0.toGL N c ∈ Γ.map (mapGL ℚ) := by
    rw [Sigma0.toGL_gamma0ToSigma0]
    exact Subgroup.mem_map_of_mem _ γ.property
  -- The cosets of the shifted family `δᵢ c` are those of `δᵢ`, translated by `c`.
  have hshift (i : ι) :
      op (Sigma0.toGL N (δ i * c)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        op (Sigma0.toGL N c) • op (Sigma0.toGL N (δ i)) •
          (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    rw [map_mul, op_mul, mul_smul]
  have hsum : slashSum act (fun i ↦ δ i * c) φ = slashSum act δ φ := by
    refine slashSum_eq_of_iUnion_eq hact hΓ hφ ?_ ?_ hinj
    · -- Right multiplication by `c ∈ Γ` preserves the double coset `Γ g Γ`.
      have hdc : op (Sigma0.toGL N c) • doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
          (Γ.map (mapGL ℚ)) =
            doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) := by
        ext x
        rw [Set.mem_smul_set_iff_inv_smul_mem, ← op_inv, op_smul_eq_mul,
          mul_mem_doubleCoset_iff_right (inv_mem hc)]
      simp_rw [hshift, ← Set.smul_set_iUnion, ← hcover, hdc]
    · simp_rw [hshift]
      exact (MulAction.injective (op (Sigma0.toGL N c))).comp hinj
  calc slash act c (slashSum act δ φ) = slashSum act (fun i ↦ δ i * c) φ := by
        simp [slashSum_apply, slash_mul]
    _ = slashSum act δ φ := hsum

/-! ### The Hecke operators `T_p` and `U_q` at level `Γ₀(N)` -/

variable (act) in
/-- **The Hecke operator `U_q`**: `φ ∣ U_q = ∑_{b < q} φ ∣ !![1, b; 0, q]`. For a prime `q ∣ N` it
is the operator of the double coset `Γ₀(N) diag(1, q) Γ₀(N)` and preserves `Symb_{Γ₀(N)}(V)`
(`heckeU_mem_symb`). -/
noncomputable def heckeU (q : ℕ) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  slashSum act fun b : Fin q ↦
    ⟨!![1, (b : ℤ); 0, (q : ℤ)], one_upperTriangular_mem_Sigma0 _ (by have := b.pos; omega)⟩

/-- The defining equation of `heckeU`. -/
theorem heckeU_def (q : ℕ) :
    heckeU act q = slashSum act fun b : Fin q ↦
      ⟨!![1, (b : ℤ); 0, (q : ℤ)], one_upperTriangular_mem_Sigma0 _ (by have := b.pos; omega)⟩ :=
  (rfl)

variable (act) in
/-- **The Hecke operator `T_p`**: `φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` when
`p` is positive and coprime to `N`, and `T_p = U_p` otherwise. For every prime `p` it is
the operator of the double coset `Γ₀(N) diag(1, p) Γ₀(N)` and preserves `Symb_{Γ₀(N)}(V)`
(`heckeT_mem_symb`); for `p ∣ N` it is `U_p` (`heckeT_of_dvd`). -/
noncomputable def heckeT (p : ℕ) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  (if h : 0 < p ∧ p.Coprime N then
    slash act ⟨!![(p : ℤ), 0; 0, 1], (diagonal_mem_Sigma0_iff (by omega)).mpr (by simpa using h.2)⟩
  else 0) + heckeU act p

/-- The defining equation of `heckeT`. -/
theorem heckeT_def (p : ℕ) :
    heckeT act p = (if h : 0 < p ∧ p.Coprime N then
      slash act ⟨!![(p : ℤ), 0; 0, 1],
        (diagonal_mem_Sigma0_iff (by omega)).mpr (by simpa using h.2)⟩
    else 0) + heckeU act p :=
  (rfl)

/-- The formula for `T_p` when `p` is positive and coprime to `N`. -/
theorem heckeT_of_coprime {p : ℕ} (hmem : !![(p : ℤ), 0; 0, 1] ∈ Sigma0 N) :
    heckeT act p = slash act ⟨!![(p : ℤ), 0; 0, 1], hmem⟩ + heckeU act p := by
  have hp : (p : ℤ) ≠ 0 := by
    have h := det_ne_zero_of_mem_Sigma0 hmem
    rwa [det_fin_two_of, mul_one, mul_zero, sub_zero] at h
  have hcop : p.Coprime N := by simpa using (diagonal_mem_Sigma0_iff hp).mp hmem
  rw [heckeT_def, dite_eq_left (⟨by omega, hcop⟩ : 0 < p ∧ p.Coprime N)]

/-- **`T_p = U_p` for `p ∣ N`**, `p ≠ 1`: the diagonal term is absent. -/
theorem heckeT_of_dvd {p : ℕ} (hp : p ≠ 1) (hpN : p ∣ N) : heckeT act p = heckeU act p := by
  have h : ¬ (0 < p ∧ p.Coprime N) := fun h ↦ hp (Nat.Coprime.eq_one_of_dvd h.2 hpN)
  rw [heckeT_def, dite_eq_right h, zero_add]

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` preserves the modular symbols of level `Γ₀(N)`** for a prime `q ∣ N`. -/
theorem heckeU_mem_symb (hact : IsSlashExtension act ρ) {q : ℕ} (hq : q.Prime) (hqN : q ∣ N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeU act q φ ∈ symb ρ := by
  refine slashSum_mem_symb hact le_rfl (g := natDiagGL 2 ![1, q]) ?_ ?_ hφ
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hq hqN]
    simp only [Sigma0.toGL_eq_upperTriRep]
  · intro i j hij
    exact op_upperTriRep_smul_injective (G := Gamma0 N)
      (by simpa only [Sigma0.toGL_eq_upperTriRep] using hij)

/-- **`T_p` preserves the modular symbols of level `Γ₀(N)`** for every prime `p`. -/
theorem heckeT_mem_symb (hact : IsSlashExtension act ρ) {p : ℕ} (hp : p.Prime)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeT act p φ ∈ symb ρ := by
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hp.ne_one hpN]
    exact heckeU_mem_symb hact hp hpN hφ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
  have hmem : !![(p : ℤ), 0; 0, 1] ∈ Sigma0 N :=
    (diagonal_mem_Sigma0_iff (by exact_mod_cast hp.ne_zero)).mpr (by simpa using hcop)
  -- `T_p` is the sum over the `p + 1` representatives, indexed by `Option (Fin p)`.
  let δ : Option (Fin p) → Sigma0 N
    | none => ⟨!![(p : ℤ), 0; 0, 1], hmem⟩
    | some b => ⟨!![1, (b : ℤ); 0, (p : ℤ)], one_upperTriangular_mem_Sigma0 _ (by
        exact_mod_cast hp.ne_zero)⟩
  have hT : heckeT act p = slashSum act δ := by
    rw [heckeT_of_coprime hmem, heckeU_def, slashSum_def, slashSum_def, Fintype.sum_option]
  -- Each coset `Γ₀(N) δᵢ` is the coset of the representative `primeRep σ p i` of
  -- `Γ₀(N) diag(1, p) Γ₀(N)`, where `σ ∈ Γ₀(N)` has bottom row `(N, p)`.
  set σ := gamma0Twist N p hcop
  have hfun : (fun i ↦ op (Sigma0.toGL N (δ i)) •
      ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep σ p i) • ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    funext i
    cases i with
    | none =>
      refine (rightCoset_eq_iff _).mpr ?_
      rw [primeRep_none, Sigma0.toGL_eq_scaleRep hp.pos, mul_inv_cancel_right]
      exact Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hcop)
    | some b =>
      rw [primeRep_some]
      exact congrArg (op · • _) (Sigma0.toGL_eq_upperTriRep b _)
  rw [hT]
  refine slashSum_mem_symb hact le_rfl (g := natDiagGL 2 ![1, p]) ?_ ?_ hφ
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp
      (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)]
    exact congrArg Set.iUnion hfun.symm
  · rw [hfun]
    exact op_primeRep_smul_injective hp.one_lt

end TauCeti.ModularSymbol
