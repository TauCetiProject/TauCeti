/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Prolongation
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# The cyclotomic character of an absolute Galois group

The character `localCyclotomicCharacter p K` records the action of
`Field.absoluteGaloisGroup K` on roots of unity of `p`-power order in an algebraic closure.
It is Mathlib's cyclotomic character restricted from ring automorphisms to the Galois group.
The pointwise equation fixes this choice of character for later arithmetic comparisons.
Its bundled form `continuousLocalCyclotomicCharacter p K` is the continuous homomorphism that the
twisted coefficients `TauCeti.ZModTwist` and the prescription property
`TauCeti.HasPrescriptionProperty` take. It factors through the topological abelianization as
`abelianizedLocalCyclotomicCharacter p K`, which is how it is evaluated on Artin symbols.
It is trivial when `K` has characteristic `p` (`cyclotomicCharacter_eq_one_of_charP`).
The character is natural along field extensions (`localCyclotomicCharacter_mapOfAlgebra`,
`continuousLocalCyclotomicCharacter_comp_mapOfAlgebra`,
`localCyclotomicCharacter_mapOfProlongation`, `localCyclotomicCharacter_map`), so the
image of `G_L` lies in that of `G_K` for every extension `L/K`
(`range_localCyclotomicCharacter_le_range`).

For `N` nonzero in `K`, `localModularCyclotomicCharacter K N` is the companion character mod `N`:
Mathlib's `modularCyclotomicCharacter` on `G_K`, the action on the `N`-th roots of unity, with its
power equation, its uniqueness, continuity for the Krull topology, its open kernel (the fixing
subgroup of `K(ζ)` for a primitive `N`-th root of unity `ζ`, that is the automorphisms over `K(ζ)`:
`localModularCyclotomicCharacter_restrictScalars_eq_one` and
`exists_restrictScalars_eq_of_localModularCyclotomicCharacter_eq_one`), compatibility with reduction
to a divisor of `N`, and surjectivity when the `N`-th cyclotomic polynomial is irreducible over `K`.
On the units of `AlgebraicClosure K` written additively, `σ` multiplies the `N`-torsion by
`χ_N(σ)` (`smul_eq_val_localModularCyclotomicCharacter_nsmul`), and conjugate elements have the same
character (`localModularCyclotomicCharacter_conj`). For elements of `Gal(AlgebraicClosure K/K)`,
which is `Field.absoluteGaloisGroup K` only by definition, the homomorphism laws are
`localModularCyclotomicCharacter_mul` and `localModularCyclotomicCharacter_inv`.
For `N = p ^ k` it is the reduction of `localCyclotomicCharacter p K` modulo `p ^ k`
(`toZModPow_localCyclotomicCharacter`, and on units
`unitsToZModPow_comp_localCyclotomicCharacter`).
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- The `p`-adic cyclotomic character on the absolute Galois group of `K`. -/
noncomputable def localCyclotomicCharacter :
    Field.absoluteGaloisGroup K →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) p).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure K/K) (AlgebraicClosure K))

/-- The local character is Mathlib's cyclotomic character evaluated on the underlying
ring automorphism. -/
@[simp]
theorem localCyclotomicCharacter_apply (σ : Field.absoluteGaloisGroup K) :
    localCyclotomicCharacter p K σ =
      cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv :=
  (rfl)

/-- The cyclotomic character is continuous for the Krull topology on the absolute
Galois group and the `p`-adic topology on the units. -/
theorem localCyclotomicCharacter_continuous :
    Continuous (localCyclotomicCharacter p K) := by
  exact cyclotomicCharacter.continuous p K (AlgebraicClosure K)

/-- The `p`-adic cyclotomic character on the absolute Galois group of `K`, as a continuous
homomorphism. -/
noncomputable def continuousLocalCyclotomicCharacter :
    Field.absoluteGaloisGroup K →ₜ* ℤ_[p]ˣ :=
  ⟨localCyclotomicCharacter p K, localCyclotomicCharacter_continuous p K⟩

/-- The bundled continuous character takes the values of the cyclotomic character. -/
@[simp]
theorem continuousLocalCyclotomicCharacter_apply (σ : Field.absoluteGaloisGroup K) :
    continuousLocalCyclotomicCharacter p K σ = localCyclotomicCharacter p K σ :=
  (rfl)

/-- The `p`-adic cyclotomic character on the topological abelianization of the absolute Galois
group of `K`, through which the cyclotomic character factors since `ℤ_[p]ˣ` is commutative. -/
noncomputable def abelianizedLocalCyclotomicCharacter :
    Field.absoluteGaloisGroupAbelianization K →ₜ* ℤ_[p]ˣ :=
  TopologicalAbelianization.lift (continuousLocalCyclotomicCharacter p K)

/-- On the class of `σ`, the abelianized cyclotomic character is the cyclotomic character
of `σ`. -/
@[simp]
theorem abelianizedLocalCyclotomicCharacter_mk (σ : Field.absoluteGaloisGroup K) :
    abelianizedLocalCyclotomicCharacter p K (σ : Field.absoluteGaloisGroupAbelianization K) =
      localCyclotomicCharacter p K σ :=
  TopologicalAbelianization.lift_mk _ σ

/-- In characteristic `p` the abelianized `p`-adic cyclotomic character is trivial. -/
@[simp]
theorem abelianizedLocalCyclotomicCharacter_eq_one_of_charP [CharP K p]
    (g : Field.absoluteGaloisGroupAbelianization K) :
    abelianizedLocalCyclotomicCharacter p K g = 1 := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [abelianizedLocalCyclotomicCharacter_mk, localCyclotomicCharacter_apply,
    cyclotomicCharacter_eq_one_of_charP]

section Naturality

variable (L : Type*) [Field L] [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- **The cyclotomic character along a field extension.** The cyclotomic character of
`g ∈ G_L` is that of its image `Field.absoluteGaloisGroup.mapOfAlgebra K L g` in `G_K`. -/
theorem localCyclotomicCharacter_mapOfAlgebra (g : Field.absoluteGaloisGroup L) :
    localCyclotomicCharacter p K (Field.absoluteGaloisGroup.mapOfAlgebra K L g) =
      localCyclotomicCharacter p L g := by
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  exact (cyclotomicCharacter_eq_of_injective p
    (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective
    (fun _ x _ ↦ (absoluteGaloisGroup_mapOfAlgebra_commutes K L g x).symm)
    fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K).symm

/-- **The continuous cyclotomic character along a field extension**: precomposed with
`Field.absoluteGaloisGroup.mapOfAlgebra K L : G_L → G_K`, the cyclotomic character of `G_K` is
that of `G_L`. -/
@[simp]
theorem continuousLocalCyclotomicCharacter_comp_mapOfAlgebra :
    (continuousLocalCyclotomicCharacter p K).comp (Field.absoluteGaloisGroup.mapOfAlgebra K L) =
      continuousLocalCyclotomicCharacter p L := by
  refine ContinuousMonoidHom.ext fun σ ↦ ?_
  rw [ContinuousMonoidHom.comp_toFun, continuousLocalCyclotomicCharacter_apply,
    continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_mapOfAlgebra]

omit [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] in
variable {L} in
/-- **The cyclotomic character along a chosen embedding of algebraic closures.** The cyclotomic
character of `g ∈ G_L` is that of its restriction `Field.absoluteGaloisGroup.mapOfProlongation e g`
in `G_K` along a `K`-embedding `e` of algebraic closures. -/
theorem localCyclotomicCharacter_mapOfProlongation
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (g : Field.absoluteGaloisGroup L) :
    localCyclotomicCharacter p K (Field.absoluteGaloisGroup.mapOfProlongation e g) =
      localCyclotomicCharacter p L g := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) := .of_algHom e
  have he : IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L) = e :=
    AlgHom.ext fun x ↦ by rw [IsScalarTower.toAlgHom_apply, e.algebraMap_toAlgebra_apply]
  rw [← localCyclotomicCharacter_mapOfAlgebra p K L g,
    ← Field.absoluteGaloisGroup.mapOfProlongation_toAlgHom, he]

end Naturality

section Map

variable {K} {L : Type*} [Field L]

/-- **The cyclotomic character along a field embedding** `f : K →+* L`: the cyclotomic character
of `g ∈ G_L` is that of its image `Field.absoluteGaloisGroup.map f g` in `G_K`. -/
theorem localCyclotomicCharacter_map (f : K →+* L) (g : Field.absoluteGaloisGroup L) :
    localCyclotomicCharacter p K (Field.absoluteGaloisGroup.map f g) =
      localCyclotomicCharacter p L g :=
  letI := f.toAlgebra
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  localCyclotomicCharacter_mapOfAlgebra p K L g

end Map

variable (L : Type*) [Field L] [Algebra K L]

/-- **The cyclotomic image of `G_L` lies in that of `G_K`** for any field extension `L/K`. -/
theorem range_localCyclotomicCharacter_le_range :
    (localCyclotomicCharacter p L).range ≤ (localCyclotomicCharacter p K).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨Field.absoluteGaloisGroup.map (algebraMap K L) g,
    localCyclotomicCharacter_map p (algebraMap K L) g⟩

/-- A purely inseparable extension does not change the image of the cyclotomic character. -/
theorem range_localCyclotomicCharacter_eq_of_isPurelyInseparable [IsPurelyInseparable K L] :
    (localCyclotomicCharacter p L).range = (localCyclotomicCharacter p K).range := by
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  refine le_antisymm (range_localCyclotomicCharacter_le_range p K L) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨σ, rfl⟩ := (bijective_absoluteGaloisGroup_mapOfAlgebra K L).surjective g
  exact ⟨σ, (localCyclotomicCharacter_mapOfAlgebra p K L σ).symm⟩

section Modular

variable (N : ℕ) [NeZero (N : K)]

/-- The cyclotomic character mod `N` on the absolute Galois group of `K`, its action on the
`N`-th roots of unity in `AlgebraicClosure K`. -/
noncomputable def localModularCyclotomicCharacter : Field.absoluteGaloisGroup K →* (ZMod N)ˣ :=
  haveI : NeZero N := .of_neZero_natCast K
  (modularCyclotomicCharacter (AlgebraicClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) N)).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure K/K) (AlgebraicClosure K))

/-- The cyclotomic character mod `N` at `σ` is Mathlib's `modularCyclotomicCharacter` at `σ`
viewed as a ring automorphism of `AlgebraicClosure K`. -/
theorem localModularCyclotomicCharacter_apply (σ : Field.absoluteGaloisGroup K) :
    haveI : NeZero N := .of_neZero_natCast K
    localModularCyclotomicCharacter K N σ = modularCyclotomicCharacter (AlgebraicClosure K)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) N) σ.toRingEquiv :=
  (rfl)

/-- `σ ζ = ζ ^ χ_N(σ)` for every `N`-th root of unity `ζ`. -/
theorem localModularCyclotomicCharacter_spec (σ : Field.absoluteGaloisGroup K)
    {ζ : (AlgebraicClosure K)ˣ} (hζ : ζ ∈ rootsOfUnity N (AlgebraicClosure K)) :
    σ.toRingEquiv ζ = ζ ^ (localModularCyclotomicCharacter K N σ : ZMod N).val := by
  have : NeZero N := .of_neZero_natCast K
  rw [localModularCyclotomicCharacter_apply]
  exact modularCyclotomicCharacter.spec _ _ σ.toRingEquiv hζ

variable {K N} in
/-- On the `N`-torsion of the units of `AlgebraicClosure K`, written additively, `σ` acts as
multiplication by `χ_N(σ)`. -/
theorem smul_eq_val_localModularCyclotomicCharacter_nsmul (σ : Gal(AlgebraicClosure K/K))
    {u : Additive (AlgebraicClosure K)ˣ} (hu : N • u = 0) :
    σ • u = (localModularCyclotomicCharacter K N σ : ZMod N).val • u := by
  have hmem : u.toMul ∈ rootsOfUnity N (AlgebraicClosure K) := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_nsmul, Units.val_pow_eq_pow_val, AlgEquiv.coe_toMul_smul]
  -- the value of `σ` as an algebra automorphism is that of `σ.toRingEquiv`, by definition
  exact localModularCyclotomicCharacter_spec K N σ hmem

/-- The mod `N` cyclotomic character is multiplicative on `Gal(AlgebraicClosure K/K)`. Its source
`Field.absoluteGaloisGroup K` is that group only by definition, so `rw [map_mul]` does not apply to
elements of `Gal(AlgebraicClosure K/K)`; this form does. -/
@[simp]
theorem localModularCyclotomicCharacter_mul (σ τ : Gal(AlgebraicClosure K/K)) :
    localModularCyclotomicCharacter K N (σ * τ : Gal(AlgebraicClosure K/K)) =
      localModularCyclotomicCharacter K N σ * localModularCyclotomicCharacter K N τ :=
  map_mul (localModularCyclotomicCharacter K N) σ τ

/-- The mod `N` cyclotomic character commutes with inverses on `Gal(AlgebraicClosure K/K)`; see
`localModularCyclotomicCharacter_mul`. -/
@[simp]
theorem localModularCyclotomicCharacter_inv (σ : Gal(AlgebraicClosure K/K)) :
    localModularCyclotomicCharacter K N (σ⁻¹ : Gal(AlgebraicClosure K/K)) =
      (localModularCyclotomicCharacter K N σ)⁻¹ :=
  map_inv (localModularCyclotomicCharacter K N) σ

/-- The mod `N` cyclotomic character takes the same value at conjugate elements. This is not tagged
`simp`, as `simp` proves it from `localModularCyclotomicCharacter_mul` and
`localModularCyclotomicCharacter_inv`. -/
theorem localModularCyclotomicCharacter_conj (σ τ : Gal(AlgebraicClosure K/K)) :
    localModularCyclotomicCharacter K N (τ * σ * τ⁻¹ : Gal(AlgebraicClosure K/K)) =
      localModularCyclotomicCharacter K N σ := by
  rw [localModularCyclotomicCharacter_mul, localModularCyclotomicCharacter_mul,
    localModularCyclotomicCharacter_inv, mul_inv_cancel_comm]

/-- If `σ ζ = ζ ^ c` for every `N`-th root of unity `ζ`, then `c = χ_N(σ)`. -/
theorem localModularCyclotomicCharacter_unique (σ : Field.absoluteGaloisGroup K) {c : ZMod N}
    (hc : ∀ ζ ∈ rootsOfUnity N (AlgebraicClosure K), σ.toRingEquiv ζ = ζ ^ c.val) :
    c = localModularCyclotomicCharacter K N σ := by
  have : NeZero N := .of_neZero_natCast K
  rw [localModularCyclotomicCharacter_apply]
  exact modularCyclotomicCharacter.unique _ _ σ.toRingEquiv hc

/-- The cyclotomic character mod `N` is continuous for the Krull topology. -/
theorem continuous_localModularCyclotomicCharacter :
    Continuous (localModularCyclotomicCharacter K N) :=
  haveI : NeZero N := .of_neZero_natCast K
  modularCyclotomicCharacter.continuous _

/-- The kernel of the cyclotomic character mod `N` is open in the Krull topology. -/
theorem isOpen_ker_localModularCyclotomicCharacter :
    IsOpen ((localModularCyclotomicCharacter K N).ker : Set (Field.absoluteGaloisGroup K)) :=
  (continuous_localModularCyclotomicCharacter K N).isOpen_preimage _ (isOpen_discrete {1})

variable {N} in
/-- Reducing the cyclotomic character mod `M` modulo a divisor `N` of `M` gives the cyclotomic
character mod `N`. -/
@[simp]
theorem unitsMap_localModularCyclotomicCharacter {M : ℕ} [NeZero (M : K)] (h : N ∣ M)
    (σ : Field.absoluteGaloisGroup K) :
    ZMod.unitsMap h (localModularCyclotomicCharacter K M σ) =
      localModularCyclotomicCharacter K N σ := by
  have : NeZero N := .of_neZero_natCast K
  have : NeZero M := .of_neZero_natCast K
  rw [localModularCyclotomicCharacter_apply, localModularCyclotomicCharacter_apply]
  exact modularCyclotomicCharacter.unitsMap h _ _ _

variable {K N} in
/-- If the cyclotomic character mod `M` at `σ` is the class of `a`, so is the cyclotomic character
mod `N` for a divisor `N` of `M`. -/
theorem coe_localModularCyclotomicCharacter_eq_of_dvd {M : ℕ} [NeZero (M : K)] (h : N ∣ M)
    {σ : Field.absoluteGaloisGroup K} {a : ℕ}
    (ha : (localModularCyclotomicCharacter K M σ : ZMod M) = a) :
    (localModularCyclotomicCharacter K N σ : ZMod N) = a := by
  rw [← unitsMap_localModularCyclotomicCharacter K h σ, ZMod.unitsMap_val, ha,
    ZMod.cast_natCast h]

variable {K N} in
/-- The kernel of the cyclotomic character mod `M` lies in that of the cyclotomic character mod
any divisor `N` of `M`. -/
theorem localModularCyclotomicCharacter_eq_one_of_dvd {M : ℕ} [NeZero (M : K)] (h : N ∣ M)
    {σ : Field.absoluteGaloisGroup K} (hσ : localModularCyclotomicCharacter K M σ = 1) :
    localModularCyclotomicCharacter K N σ = 1 := by
  rw [← unitsMap_localModularCyclotomicCharacter K h σ, hσ, map_one]

variable {p} in
/-- Reducing the `p`-adic cyclotomic character modulo `p ^ k` gives the cyclotomic character
mod `p ^ k`. -/
theorem toZModPow_localCyclotomicCharacter {k : ℕ} [NeZero ((p ^ k : ℕ) : K)]
    (σ : Field.absoluteGaloisGroup K) :
    PadicInt.toZModPow k (localCyclotomicCharacter p K σ : ℤ_[p]) =
      (localModularCyclotomicCharacter K (p ^ k) σ : ZMod (p ^ k)) := by
  rcases k with _ | k
  · -- Both sides lie in `ZMod (p ^ 0) = ZMod 1`.
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have : NeZero (p ^ (k + 1)) := .of_neZero_natCast K
  have : NeZero (p : K) := ⟨fun h ↦ NeZero.ne ((p ^ (k + 1) : ℕ) : K) <| by
    rw [Nat.cast_pow, h, zero_pow k.succ_ne_zero]⟩
  rw [localCyclotomicCharacter_apply, localModularCyclotomicCharacter_apply,
    cyclotomicCharacter.toZModPow]

variable {p} in
/-- Reducing the `p`-adic cyclotomic character modulo `p ^ k` on units gives the cyclotomic
character mod `p ^ k`. -/
@[simp]
theorem unitsToZModPow_comp_localCyclotomicCharacter (k : ℕ) [NeZero ((p ^ k : ℕ) : K)] :
    (PadicInt.unitsToZModPow (p := p) k : ℤ_[p]ˣ →* (ZMod (p ^ k))ˣ).comp
      (localCyclotomicCharacter p K) =
      localModularCyclotomicCharacter K (p ^ k) :=
  MonoidHom.ext fun σ ↦ Units.ext <|
    (PadicInt.coe_unitsToZModPow_apply k _).trans (toZModPow_localCyclotomicCharacter K σ)

open IntermediateField in
variable {N} in
/-- The kernel of the cyclotomic character mod `N` fixes exactly `K(ζ)` for a primitive `N`-th root
of unity `ζ` of `AlgebraicClosure K`. -/
theorem ker_localModularCyclotomicCharacter_eq_fixingSubgroup {ζ : AlgebraicClosure K}
    (hζ : IsPrimitiveRoot ζ N) :
    (localModularCyclotomicCharacter K N).ker = K⟮ζ⟯.fixingSubgroup := by
  have : NeZero N := .of_neZero_natCast K
  ext σ
  have hfix (τ : Gal(AlgebraicClosure K/K)) :
      τ ∈ K⟮ζ⟯.fixingSubgroup ↔ hζ.autToPow K τ = 1 := by
    rw [hζ.adjoin_singleton_eq_adjoin_nth_roots,
      hζ.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow, MonoidHom.mem_ker]
  -- `Field.absoluteGaloisGroup K` is by definition `Gal(AlgebraicClosure K/K)`, so the two
  -- memberships are compared through `Iff.trans` rather than by rewriting.
  refine MonoidHom.mem_ker.trans (Iff.trans ?_ (hfix σ).symm)
  rw [hζ.autToPow_eq_modularCyclotomicCharacter N K σ, localModularCyclotomicCharacter_apply]

section Adjoin

open IntermediateField

variable {K N} {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ N)
include hζ

/-- An element of `G_K` has trivial cyclotomic character mod `N` exactly when it fixes `K(ζ)`, for
a primitive `N`-th root of unity `ζ`. -/
theorem localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup
    (g : Gal(AlgebraicClosure K/K)) :
    localModularCyclotomicCharacter K N g = 1 ↔ g ∈ K⟮ζ⟯.fixingSubgroup :=
  -- as in `ker_localModularCyclotomicCharacter_eq_fixingSubgroup`, the memberships are compared
  -- through `Iff.trans`, since `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)` only by
  -- definition
  MonoidHom.mem_ker.symm.trans
    (SetLike.ext_iff.mp (ker_localModularCyclotomicCharacter_eq_fixingSubgroup K hζ) g)

/-- An automorphism of `AlgebraicClosure K` over `K(ζ)`, for a primitive `N`-th root of unity `ζ`,
has trivial cyclotomic character mod `N`. -/
@[simp]
theorem localModularCyclotomicCharacter_restrictScalars_eq_one
    (g : AlgebraicClosure K ≃ₐ[K⟮ζ⟯] AlgebraicClosure K) :
    localModularCyclotomicCharacter K N (g.restrictScalars K) = 1 :=
  (localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hζ _).mpr
    (K⟮ζ⟯.restrictScalars_mem_fixingSubgroup g)

/-- An element of `G_K` with trivial cyclotomic character mod `N` is the restriction of scalars of
an automorphism over `K(ζ)`, for a primitive `N`-th root of unity `ζ`. -/
theorem exists_restrictScalars_eq_of_localModularCyclotomicCharacter_eq_one
    {g : Gal(AlgebraicClosure K/K)} (hg : localModularCyclotomicCharacter K N g = 1) :
    ∃ g' : AlgebraicClosure K ≃ₐ[K⟮ζ⟯] AlgebraicClosure K, g'.restrictScalars K = g :=
  ⟨fixingSubgroupEquiv K⟮ζ⟯
    ⟨g, (localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hζ g).mp hg⟩,
    K⟮ζ⟯.restrictScalars_fixingSubgroupEquiv _⟩

/-- Over a perfect field `K`, an element of `AlgebraicClosure K` lies in `K(ζ)`, for a primitive
`N`-th root of unity `ζ`, exactly when it is fixed by every element of `G_K` with trivial
cyclotomic character mod `N`. -/
theorem mem_adjoin_iff_forall_localModularCyclotomicCharacter_eq_one [PerfectField K]
    {y : AlgebraicClosure K} :
    y ∈ K⟮ζ⟯ ↔
      ∀ g : Gal(AlgebraicClosure K/K), localModularCyclotomicCharacter K N g = 1 → g y = y := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K⟮ζ⟯, mem_fixedField_iff]
  exact forall_congr' fun g ↦
    imp_congr_left (localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hζ g).symm

end Adjoin

variable {K N} in
/-- If the `N`-th cyclotomic polynomial is irreducible over `K`, the cyclotomic character mod `N`
of `G_K` is surjective. -/
theorem surjective_localModularCyclotomicCharacter_of_irreducible
    (hirr : Irreducible (Polynomial.cyclotomic N K)) :
    Function.Surjective (localModularCyclotomicCharacter K N) := by
  have : NeZero N := .of_neZero_natCast K
  intro u
  -- `Field.absoluteGaloisGroup K` is by definition `Gal(AlgebraicClosure K/K)`.
  obtain ⟨σ, hσ⟩ := modularCyclotomicCharacter_surjective_of_irreducible
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) N) hirr u
  exact ⟨σ, (localModularCyclotomicCharacter_apply K N σ).trans hσ⟩

end Modular

end TauCeti
