/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.Transfer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LineCongruence
public import Mathlib.GroupTheory.Index
-- Non-public, used only in the proofs: `ZMod.card_units`, the evaluation of the first isomorphism
-- theorem on a class, and the local ring homomorphism `PadicInt.toZMod`.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.Padics.RingHoms
-- Non-public, used only in the proofs: products of similitudes acting on vectors, and the Levi
-- embedding of the diagonal matrices used to lift a unit of `K` to an element of the Klingen level.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi

/-!
# The Klingen level subgroups `Π(f) ⊇ Π⁺(f)` of the symplectic similitude group

Let `K` be a field and `e_{inl i}` one of the first `g` standard basis vectors of `K^(l ⊕ l)`.
Every line is isotropic for the standard alternating form, and the **Klingen parabolic subgroup**
`TauCeti.GSp.klingenParabolic l K i` of `GSp(l ⊕ l, K)` is the stabiliser of the line
`K ∙ e_{inl i}`, the intersection of `GSp(l ⊕ l, K)` with `TauCeti.lineStabilizer K (inl i)`: the
similitudes whose `inl i`-th column vanishes off the diagonal. Its **Klingen character**
`TauCeti.GSp.klingenCharacter` is the eigenvalue `γ ↦ γ_{inl i, inl i}` of `γ` on that line, the
restriction of `TauCeti.lineStabilizerChar`.

A parahoric subgroup is the preimage of a parabolic subgroup under reduction to the residue
field. Accordingly, for a ring morphism `f : R →+* K` to a field, the **Klingen level subgroups**
are

* `Π(f) = {γ : f(γ) stabilises the line K ∙ e_{inl i}}` (`TauCeti.GSp.klingenLevel`), the
  preimage of the Klingen parabolic under reduction;
* `Π⁺(f) = {γ ∈ Π(f) : f(γ_{inl i, inl i}) = 1}` (`TauCeti.GSp.klingenLevelPlus`), the kernel of
  the Klingen character of the reduction (`TauCeti.GSp.klingenLevel.character`).

For `R = ℤ_x`, `f` the reduction modulo the prime `x` and `l = Fin 2`, the group `Π(f)` is the
Klingen parahoric subgroup `Π(x)` of `GSp₄(ℤ_x)`, the elements whose reduction modulo `x`
stabilises the line `𝔽_x e₁`, and `Π⁺(f)` is its subgroup `Π(x)⁺` fixing `e₁` modulo `x`. In
terms of level structures on abelian surfaces, `Π(x)` corresponds to a subgroup of order `x` of
the `x`-torsion and `Π(x)⁺` to a generator of it. When `f` is surjective and reflects units,
every unit of `K` is the Klingen character of some `γ ∈ Π(f)`, given by a diagonal Levi element,
so

```text
Π(f) / Π⁺(f) ≃* Kˣ        (TauCeti.GSp.klingenLevel.quotientKlingenLevelPlusEquivUnits).
```

For the reduction modulo `x` this is `Π(x) / Π(x)⁺ ≃* (ℤ/xℤ)ˣ`, of order `x - 1`
(`TauCeti.GSp.relIndex_klingenLevelPlus_toZMod`): the deck group of the cover of Siegel
threefolds from level `Π(x)⁺` to level `Π(x)`, through which the auxiliary diamond operators of
Taylor–Wiles patching at Klingen level act. Both groups contain the principal congruence
subgroup `Γ(f)`, and `Π⁺(f)` contains the Siegel-type `Γ₁(f)`.

## Main definitions

* `TauCeti.GSp.klingenParabolic`: the stabiliser of the line `K ∙ e_{inl i}` in `GSp(l ⊕ l, K)`.
* `TauCeti.GSp.klingenCharacter`: its character `γ ↦ γ_{inl i, inl i}`.
* `TauCeti.GSp.klingenLevel`, `TauCeti.GSp.klingenLevelPlus`: the level subgroups `Π(f)` and
  `Π⁺(f)`.
* `TauCeti.GSp.klingenLevel.character`: the Klingen character of the reduction, `Π(f) →* Kˣ`.
* `TauCeti.GSp.klingenLevel.quotientKlingenLevelPlusEquivUnits`: `Π(f) / Π⁺(f) ≃* Kˣ`.

## Main results

* `TauCeti.GSp.apply_inr_eq_zero_of_mem_klingenParabolic`: the Klingen parabolic also stabilises
  the orthogonal hyperplane `e_{inl i}^⊥`, so the `inr i`-th row of its elements vanishes off the
  diagonal.
* `TauCeti.GSp.mem_klingenLevel_iff`, `TauCeti.GSp.mem_klingenLevelPlus_iff`: the congruence
  conditions; `TauCeti.GSp.mem_klingenLevel_iff_map_mem` restates the first through the reduction.
* `TauCeti.GSp.inv_mul_mul_mem_klingenLevel_iff`: the conjugates of `Π(f)` by the similitudes that
  map `e_{inl i}` to another basis vector.
* `TauCeti.GSp.klingenLevel_eq_comap_lineCongruenceSubgroup`,
  `TauCeti.GSp.klingenLevel.character_eq_lineChar`: `Π(f)` and its Klingen character are the
  traces on `GSp` of the line congruence subgroup of `GL(l ⊕ l, R)` modulo `ker f` and of its line
  character.
* `TauCeti.GSp.klingenLevel.ker_character`: the kernel of the Klingen character on `Π(f)` is
  `Π⁺(f)`, which is therefore normal in `Π(f)`.
* `TauCeti.GSp.klingenLevel.character_surjective`: the Klingen character is surjective when `f`
  is surjective and reflects units.
* `TauCeti.GSp.relIndex_klingenLevelPlus`: `[Π(f) : Π⁺(f)] = |Kˣ|`; for the reduction of `ℤ_p`
  modulo `p`, `TauCeti.GSp.relIndex_klingenLevelPlus_toZMod` computes it as `p - 1`.
* `TauCeti.GSp.Gamma_le_klingenLevelPlus`, `TauCeti.GSp.Gamma1_le_klingenLevelPlus` and
  `TauCeti.GSp.klingenLevelPlus_le_klingenLevel`: `Γ(f) ⊆ Γ₁(f) ⊆ Π⁺(f) ⊆ Π(f)`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §§5.1–5.2 and §7.2: the
  Klingen levels `Π(x)`, `Π(x)⁺` at auxiliary primes and the diamond group `(ℤ/xℤ)ˣ`.
* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weight*, Duke
  Math. J. 169 (2020), §5.1.2: the Klingen parahoric as the stabiliser of a residual line.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [DecidableEq l] [Fintype l]

/-! ### The Klingen parabolic subgroup -/

section Parabolic

variable (l) (K : Type v) [Field K]

/-- The **Klingen parabolic subgroup** of `GSp(l ⊕ l, K)`: the stabiliser of the line
`K ∙ e_{inl i}`, that is, the similitudes whose `inl i`-th column vanishes off the diagonal. -/
def klingenParabolic (i : l) : Subgroup (GSp l K) :=
  (lineStabilizer K (Sum.inl i)).comap (GSp l K).subtype

variable {l K}

/-- Membership in the Klingen parabolic: the `inl i`-th column vanishes off the diagonal. -/
@[simp]
theorem mem_klingenParabolic_iff {i : l} {M : GSp l K} :
    M ∈ klingenParabolic l K i ↔
      ∀ k, k ≠ Sum.inl i → ((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) k (Sum.inl i) = 0 := by
  rw [klingenParabolic, Subgroup.mem_comap, Subgroup.coe_subtype, mem_lineStabilizer_iff]

variable (l K) in
/-- The **Klingen character** of the Klingen parabolic: the eigenvalue `γ_{inl i, inl i}` of `γ`
on the stable line `K ∙ e_{inl i}`, the restriction of `TauCeti.lineStabilizerChar`. -/
noncomputable def klingenCharacter (i : l) : klingenParabolic l K i →* Kˣ :=
  (lineStabilizerChar K (Sum.inl i)).comp
    (((GSp l K).subtype.comp (klingenParabolic l K i).subtype).codRestrict
      (lineStabilizer K (Sum.inl i)) fun M ↦
        mem_lineStabilizer_iff.2 (mem_klingenParabolic_iff.1 M.property))

/-- The Klingen character is the diagonal entry `γ_{inl i, inl i}`. -/
@[simp]
theorem coe_klingenCharacter (i : l) (M : klingenParabolic l K i) :
    (klingenCharacter l K i M : K) =
      (((M : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inl i) := by
  simp [klingenCharacter, MonoidHom.codRestrict_apply]

/-- **The Klingen parabolic stabilises the hyperplane `e_{inl i}^⊥`**: the `inr i`-th row of an
element of the Klingen parabolic vanishes off the diagonal. The orthogonal complement of
`K ∙ e_{inl i}` for the standard alternating form is spanned by the `e_k` with `k ≠ inr i`, and a
similitude stabilising a line stabilises its orthogonal complement. -/
theorem apply_inr_eq_zero_of_mem_klingenParabolic {i : l} {M : GSp l K}
    (hM : M ∈ klingenParabolic l K i) {b : l ⊕ l} (hb : b ≠ Sum.inr i) :
    ((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) b = 0 :=
  apply_swap_eq_zero_of_forall_apply_eq_zero (b := Sum.inl i) (mem_klingenParabolic_iff.1 hM) hb

end Parabolic

/-! ### The Klingen level subgroups -/

section Level

variable (l) {R : Type u} [CommRing R] {K : Type v} [Field K]

/-- The **Klingen level subgroup** `Π(f)`: the similitudes whose reduction along `f` lies in the
Klingen parabolic, that is, stabilises the line `K ∙ e_{inl i}`. For the reduction `ℤ_x → ℤ/xℤ`
and `l = Fin 2` this is the Klingen parahoric subgroup `Π(x)` of `GSp₄(ℤ_x)`. -/
def klingenLevel (f : R →+* K) (i : l) : Subgroup (GSp l R) :=
  (klingenParabolic l K i).comap (map l f)

variable {l}

/-- `γ ∈ Π(f)` exactly when its reduction along `f` lies in the Klingen parabolic. -/
theorem mem_klingenLevel_iff_map_mem {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevel l f i ↔ map l f M ∈ klingenParabolic l K i := by
  rw [klingenLevel, Subgroup.mem_comap]

/-- **Membership in `Π(f)`**: the reduction of the `inl i`-th column vanishes off the diagonal. -/
@[simp]
theorem mem_klingenLevel_iff {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevel l f i ↔
      ∀ k, k ≠ Sum.inl i →
        f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i)) = 0 := by
  rw [mem_klingenLevel_iff_map_mem, mem_klingenParabolic_iff]
  simp

/-- `Π(f)` is the trace on `GSp(l ⊕ l, R)` of the line congruence subgroup
`TauCeti.lineCongruenceSubgroup (inl i) (ker f)` of `GL(l ⊕ l, R)`. -/
theorem klingenLevel_eq_comap_lineCongruenceSubgroup (f : R →+* K) (i : l) :
    klingenLevel l f i =
      (lineCongruenceSubgroup (Sum.inl i) (RingHom.ker f)).comap (GSp l R).subtype := by
  ext M
  rw [mem_klingenLevel_iff, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_lineCongruenceSubgroup_iff]
  simp_rw [RingHom.mem_ker]

/-- If the similitude `x` maps `e_{inl i}` to `e_j`, then `x⁻¹ h x` lies in `Π(f)` exactly when the
reduction of `h` along `f` stabilises the line of `e_j`. -/
theorem inv_mul_mul_mem_klingenLevel_iff {f : R →+* K} {i : l} {j : l ⊕ l} {x h : GSp l R}
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) :
    x⁻¹ * h * x ∈ klingenLevel l f i ↔
      ∀ d, d ≠ j → f (((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d j) = 0 := by
  have hxd (d : l ⊕ l) : (x : GL (l ⊕ l) R).val d (Sum.inl i) = (Pi.single j 1 : l ⊕ l → R) d := by
    rw [← hx, mulVec_single_one, col_apply]
  have hhx (d : l ⊕ l) : ((h * x : GSp l R) : GL (l ⊕ l) R).val d (Sum.inl i) =
      (h : GL (l ⊕ l) R).val d j := by
    have h₁ := GeneralLinearGroup.coe_subgroup_mul_mulVec h x (Pi.single (Sum.inl i) 1)
    rw [hx, mulVec_single_one, mulVec_single_one] at h₁
    exact congrFun h₁ d
  rw [klingenLevel_eq_comap_lineCongruenceSubgroup, Subgroup.mem_comap, mul_assoc,
    Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
    inv_mul_mem_lineCongruenceSubgroup_iff]
  simp only [hhx, hxd, RingHom.mem_ker]
  refine ⟨fun ⟨r, hr⟩ d hd ↦ by simpa [hd] using hr d,
    fun H ↦ ⟨(h : GL (l ⊕ l) R).val j j, fun d ↦ ?_⟩⟩
  obtain rfl | hd := eq_or_ne d j
  · simp
  · simp [hd, H d hd]

/-- The entry of an element of `Π(f)` at `(inr i, inr i)` is a unit, if `f` reflects units: the
reduction is invertible and its `inr i`-th row vanishes off the diagonal. -/
theorem isUnit_apply_inr_of_mem_klingenLevel {f : R →+* K} [IsLocalHom f] {i : l} {M : GSp l R}
    (hM : M ∈ klingenLevel l f i) :
    IsUnit (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inr i) (Sum.inr i)) := by
  refine (isUnit_iff_ne_zero.2 fun h ↦ ?_).of_map f
  refine (GeneralLinearGroup.map f (M : GL (l ⊕ l) R)).det_ne_zero
    (det_eq_zero_of_row_eq_zero (Sum.inr i) fun e ↦ ?_)
  obtain rfl | he := eq_or_ne e (Sum.inr i)
  · simpa using h
  · simpa using apply_inr_eq_zero_of_mem_klingenParabolic (mem_klingenLevel_iff_map_mem.1 hM) he

namespace klingenLevel

variable (l) in
/-- The **Klingen character of the reduction** on `Π(f)`: `γ ↦ f(γ_{inl i, inl i})`, the
eigenvalue of the reduction of `γ` on the line `K ∙ e_{inl i}`. Its kernel is `Π⁺(f)`
(`TauCeti.GSp.klingenLevel.ker_character`). -/
noncomputable def character (f : R →+* K) (i : l) : klingenLevel l f i →* Kˣ :=
  (klingenCharacter l K i).comp
    (((map l f).comp (klingenLevel l f i).subtype).codRestrict (klingenParabolic l K i)
      fun M ↦ mem_klingenLevel_iff_map_mem.1 M.property)

/-- The Klingen character of the reduction of `γ` is `f(γ_{inl i, inl i})`. -/
@[simp]
theorem coe_character (f : R →+* K) (i : l) (M : klingenLevel l f i) :
    (character l f i M : K) =
      f ((((M : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl i)) := by
  rw [character, MonoidHom.comp_apply, coe_klingenCharacter, MonoidHom.codRestrict_apply]
  simp

/-- The Klingen character of the reduction is the line character
`TauCeti.LineCongruenceSubgroup.lineChar` of the line congruence subgroup modulo `ker f`, pushed
to `Kˣ` along `R ⧸ ker f → K`. -/
theorem character_eq_lineChar (f : R →+* K) (i : l) (M : klingenLevel l f i) :
    character l f i M =
      Units.map (RingHom.kerLift f : R ⧸ RingHom.ker f →* K)
        (LineCongruenceSubgroup.lineChar (Sum.inl i) (RingHom.ker f)
          ⟨((M : GSp l R) : GL (l ⊕ l) R),
            (klingenLevel_eq_comap_lineCongruenceSubgroup f i).le M.property⟩) := by
  ext
  simp

end klingenLevel

variable (l) in
/-- The **Klingen level subgroup** `Π⁺(f)`: the elements of `Π(f)` whose reduction fixes
`e_{inl i}`, defined as the kernel of the Klingen character of the reduction
(`TauCeti.GSp.mem_klingenLevelPlus_iff`). For the reduction `ℤ_x → ℤ/xℤ` and `l = Fin 2` this is
the subgroup `Π(x)⁺` of the Klingen parahoric `Π(x)` of `GSp₄(ℤ_x)`. -/
noncomputable def klingenLevelPlus (f : R →+* K) (i : l) : Subgroup (GSp l R) :=
  (klingenLevel.character l f i).ker.map (klingenLevel l f i).subtype

/-- `Π⁺(f) ⊆ Π(f)`. -/
theorem klingenLevelPlus_le_klingenLevel (f : R →+* K) (i : l) :
    klingenLevelPlus l f i ≤ klingenLevel l f i := by
  rintro _ ⟨M, -, rfl⟩
  exact M.property

/-- **Membership in `Π⁺(f)`**: the reduction of the `inl i`-th column is `e_{inl i}`. -/
@[simp]
theorem mem_klingenLevelPlus_iff {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevelPlus l f i ↔
      (∀ k, k ≠ Sum.inl i →
          f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i)) = 0) ∧
        f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl i)) = 1 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, klingenLevel.coe_character] at hM
    exact ⟨mem_klingenLevel_iff.1 M.property, hM⟩
  · rintro ⟨hM, h1⟩
    refine ⟨⟨M, mem_klingenLevel_iff.2 hM⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, klingenLevel.coe_character]
    exact h1

namespace klingenLevel

/-- **The kernel of the Klingen character on `Π(f)` is `Π⁺(f)`.** -/
theorem ker_character (f : R →+* K) (i : l) :
    (character l f i).ker = (klingenLevelPlus l f i).subgroupOf (klingenLevel l f i) :=
  (Subgroup.comap_map_eq_self_of_injective (klingenLevel l f i).subtype_injective _).symm

/-- **`Π⁺(f)` is normal in `Π(f)`.** -/
instance normal_klingenLevelPlus (f : R →+* K) (i : l) :
    ((klingenLevelPlus l f i).subgroupOf (klingenLevel l f i)).Normal := by
  rw [← ker_character]
  exact MonoidHom.normal_ker _

/-- When `f` is surjective and reflects units, the Klingen character of the reduction is
surjective on `Π(f)`: a unit `u` of `K` is the character of the diagonal Levi element
`diag(v, 1, …, 1, v⁻¹, 1, …, 1)`, for any unit `v` of `R` lifting `u`. -/
theorem character_surjective {f : R →+* K} [IsLocalHom f] (hf : Function.Surjective f)
    (i : l) : Function.Surjective (character l f i) := by
  intro u
  obtain ⟨v, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom f hf inferInstance u
  -- The Levi element `diag(A, (A⁻¹)ᵀ)` for the diagonal matrix `A = diag(…, v, …)`.
  set L : GSp l R := ⟨GLSymplectic.leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i v)),
    GLSymplectic_le_GSp l R
      (GLSymplectic.leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i v))).property⟩
  have hL (k : l ⊕ l) : ((L : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i) =
      if k = Sum.inl i then (v : R) else 0 := by
    rcases k with k | k
    · by_cases hk : k = i
      · subst hk
        simp [L]
      · simp [L, hk]
    · simp [L]
  refine ⟨⟨L, mem_klingenLevel_iff.2 fun k hk ↦ by simp [hL, hk]⟩, Units.ext ?_⟩
  simp [hL]

variable (l) in
/-- **`Π(f) / Π⁺(f) ≃* Kˣ`** through the Klingen character of the reduction, when `f` is
surjective and reflects units. For the reduction modulo a prime `x` this is
`Π(x) / Π(x)⁺ ≃* (ℤ/xℤ)ˣ`. -/
noncomputable def quotientKlingenLevelPlusEquivUnits {f : R →+* K} [IsLocalHom f]
    (hf : Function.Surjective f) (i : l) :
    klingenLevel l f i ⧸ (klingenLevelPlus l f i).subgroupOf (klingenLevel l f i) ≃* Kˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_character f i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (character_surjective hf i))

/-- The isomorphism `Π(f) / Π⁺(f) ≃* Kˣ` sends the class of `γ` to its Klingen character
`f(γ_{inl i, inl i})`. -/
@[simp]
theorem quotientKlingenLevelPlusEquivUnits_mk {f : R →+* K} [IsLocalHom f]
    (hf : Function.Surjective f) (i : l) (M : klingenLevel l f i) :
    quotientKlingenLevelPlusEquivUnits l hf i (QuotientGroup.mk M) = character l f i M := by
  rw [quotientKlingenLevelPlusEquivUnits, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

end klingenLevel

/-- **The index of `Π⁺(f)` in `Π(f)`** is the number of units of `K`, when `f` is surjective and
reflects units (both sides being `0` when infinite). -/
theorem relIndex_klingenLevelPlus {f : R →+* K} [IsLocalHom f] (hf : Function.Surjective f)
    (i : l) : (klingenLevelPlus l f i).relIndex (klingenLevel l f i) = Nat.card Kˣ := by
  rw [Subgroup.relIndex, ← klingenLevel.ker_character, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (klingenLevel.character_surjective hf i), Subgroup.card_top]

/-- `Γ₁(f) ⊆ Π⁺(f)`: an element whose reduction is `(1 ∗; 0 1)` fixes `e_{inl i}` modulo `f`. -/
theorem Gamma1_le_klingenLevelPlus [Nonempty l] (f : R →+* K) (i : l) :
    Gamma1 l f ≤ klingenLevelPlus l f i := by
  intro M hM
  obtain ⟨h₁₁, h₂₁, -⟩ := mem_Gamma1_iff.1 hM
  refine mem_klingenLevelPlus_iff.2 ⟨fun k hk ↦ ?_, ?_⟩
  · rcases k with k | k
    · have hki : k ≠ i := fun h ↦ hk (congrArg Sum.inl h)
      simpa [toBlocks₁₁, hki] using congrFun (congrFun h₁₁ k) i
    · simpa [toBlocks₂₁] using congrFun (congrFun h₂₁ k) i
  · simpa [toBlocks₁₁] using congrFun (congrFun h₁₁ i) i

/-- `Γ(f) ⊆ Π⁺(f)`. -/
theorem Gamma_le_klingenLevelPlus (f : R →+* K) (i : l) :
    Gamma l f ≤ klingenLevelPlus l f i := by
  have : Nonempty l := ⟨i⟩
  exact (Gamma_le_Gamma1 f).trans (Gamma1_le_klingenLevelPlus f i)

/-- `Γ(f) ⊆ Π(f)`. -/
theorem Gamma_le_klingenLevel (f : R →+* K) (i : l) : Gamma l f ≤ klingenLevel l f i :=
  (Gamma_le_klingenLevelPlus f i).trans (klingenLevelPlus_le_klingenLevel f i)

end Level

/-! ### The `p`-adic Klingen levels -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- **`[Π(p) : Π⁺(p)] = p - 1`**: the quotient `Π(p) / Π(p)⁺` of the Klingen parahoric of
`GSp(l ⊕ l, ℤ_p)` is the diamond group `(ℤ/pℤ)ˣ` of order `p - 1`. -/
theorem relIndex_klingenLevelPlus_toZMod (i : l) :
    (klingenLevelPlus l (PadicInt.toZMod (p := p)) i).relIndex
        (klingenLevel l (PadicInt.toZMod (p := p)) i) =
      p - 1 := by
  rw [relIndex_klingenLevelPlus (ZMod.ringHom_surjective _), Nat.card_eq_fintype_card,
    ZMod.card_units]

end Padic

end GSp

end TauCeti
