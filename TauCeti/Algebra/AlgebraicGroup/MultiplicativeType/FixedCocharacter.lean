/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Rational points and the cocharacters fixed by an automorphism

Let `L` be a domain over a commutative ring `k`, let `σ` be an automorphism of `L` over `k`, and let
`T = Spec H` be an affine group over `k` which becomes diagonalizable over `L`, with character group
`X` over `L`; assume that `L ⊗[k] H` is torsion-free over `L`, which is automatic if `L` is a field.
Let `A` be an `L`-algebra with an automorphism `φ` which extends `σ`, and let `F` be a `k`-algebra
over which `φ` is linear. Let `o : Aˣ → ℤ` be a `φ`-invariant homomorphism, for instance a
normalized valuation. The cocharacter `χ ↦ o (χ(t))` of a point `t` in `T(F)` is fixed by `σ`. This
file studies the resulting homomorphism from `T(F)` to the group `Hom(X, ℤ)^σ` of fixed
cocharacters.

If `F` is the fixed ring of `φ` and `u` in `Fˣ` satisfies `o u = 1`, then for a fixed cocharacter
`λ` the point `λ(u)` is rational over `F`, and `λ ↦ λ(u)` is a section of this homomorphism.

The simplest case is `F = k`, `A = L` and `φ = σ`. In another case `L` is a finite Galois extension
of a number field `k`, `F` is a completion of `k` at a place which is unramified in `L`, and `φ` is
the Frobenius of an unramified extension `A` of `F` which contains `L`.

The group of fixed cocharacters is written multiplicatively, because it is the character group of a
diagonalizable group. If `T` is a torus, this is the group scheme of coinvariants of `σ` on the dual
torus: the quotient, as a group scheme, of the torus with character group `Hom(X, ℤ)` by the image
of `y ↦ y / σ(y)`.

## Main definitions

* `TauCeti.MultiplicativeType.fixedCocharacters`: the group of cocharacters fixed by `σ`.
* `BialgHom.fixedCocharactersMap`: functoriality in the group.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint`: the homomorphism from `T(F)` to the group of
  fixed cocharacters given by `o`.
* `TauCeti.MultiplicativeType.pointOfFixedCocharacter`: the rational point `λ(u)`.

## Main results

* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_pointOfFixedCocharacter`: the section.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_mapDomain`,
  `TauCeti.MultiplicativeType.mapDomain_pointOfFixedCocharacter`: naturality in the group.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_eq_one_iff`: the kernel consists of the points
  `t` with `o (χ(t)) = 0` for all characters `χ`.
* `TauCeti.MultiplicativeType.fixedCocharacters_eq_top_of_smul_eq_self`,
  `TauCeti.MultiplicativeType.fixedCocharacters_eq_bot_of_smul_eq_inv`: all cocharacters are fixed
  if `σ` acts trivially on `X`, and only the trivial one is if `σ` acts by inversion.
* `TauCeti.MultiplicativeType.mem_fixedCocharacters_iff_of_closure_eq_top`: it is enough to test
  whether a cocharacter is fixed on generators of `X`.
* `Module.Basis.mem_fixedCocharacters_iff_of_isCycleOn`,
  `Module.Basis.fixedCocharactersMulEquivOfIsCycleOn`: if `σ` permutes a basis of `X` in one cycle,
  the fixed cocharacters are those which are constant on the basis, and if the basis is nonempty,
  they form an infinite cyclic group.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Ann. of
  Math. 183 (2016), §2.9.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6, 9.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Fixed

variable {k L : Type*} (H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- The group of cocharacters over `L` fixed by an automorphism `σ` of `L` over `k`, written
multiplicatively. -/
noncomputable def fixedCocharacters (σ : L ≃ₐ[k] L) :
    Subgroup (Multiplicative (CocharacterGroup k L H)) :=
  fixedSubgroup (cocharacterAut H σ).toMultiplicative.toMonoidHom

/-- The group of cocharacters fixed by `σ` is the fixed subgroup of the automorphism
`cocharacterAut H σ`. -/
theorem fixedCocharacters_eq_fixedSubgroup (σ : L ≃ₐ[k] L) :
    fixedCocharacters H σ = fixedSubgroup (cocharacterAut H σ).toMultiplicative.toMonoidHom := by
  rw [fixedCocharacters]

variable {H} {σ : L ≃ₐ[k] L}

/-- A cocharacter is fixed by `σ` exactly when the additive automorphism `cocharacterAut H σ` fixes
it. -/
@[simp]
theorem mem_fixedCocharacters_iff {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔ cocharacterAut H σ l.toAdd = l.toAdd := by
  rw [fixedCocharacters_eq_fixedSubgroup, mem_fixedSubgroup,
    ← Multiplicative.toAdd.injective.eq_iff]
  simp

/-- A cocharacter is fixed by `σ` exactly when it has the same pairing with `σ χ` as with `χ`, for
every character `χ`. -/
theorem mem_fixedCocharacters_iff_forall {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔
      ∀ χ : CharacterGroup k L H, l.toAdd (.ofMul (σ • χ)) = l.toAdd (.ofMul χ) := by
  rw [mem_fixedCocharacters_iff, eq_comm, ← AddEquiv.symm_apply_eq, LinearMap.ext_iff]
  simp [Additive.forall]

/-- If `σ` acts trivially on the characters, every cocharacter is fixed. -/
theorem fixedCocharacters_eq_top_of_smul_eq_self (h : ∀ χ : CharacterGroup k L H, σ • χ = χ) :
    fixedCocharacters H σ = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦ mem_fixedCocharacters_iff_forall.mpr fun χ ↦ by rw [h]

/-- If `σ` acts on the characters by inversion, only the trivial cocharacter is fixed. -/
theorem fixedCocharacters_eq_bot_of_smul_eq_inv (h : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) :
    fixedCocharacters H σ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun l hl ↦
    Multiplicative.toAdd.injective (LinearMap.ext fun χ ↦ ?_)
  rw [mem_fixedCocharacters_iff, cocharacterAut_eq_neg_of_smul_eq_inv h, AddEquiv.neg_apply] at hl
  exact self_eq_neg.mp (DFunLike.congr_fun hl χ).symm

/-- A cocharacter is fixed by `σ` exactly when it has the same pairing with `σ χ` as with `χ`, for
every `χ` in a set of generators of the character group. -/
theorem mem_fixedCocharacters_iff_of_closure_eq_top {S : Set (CharacterGroup k L H)}
    (hS : Subgroup.closure S = ⊤) {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔ ∀ χ ∈ S, l.toAdd (.ofMul (σ • χ)) = l.toAdd (.ofMul χ) := by
  refine ⟨fun h χ _ ↦ mem_fixedCocharacters_iff_forall.mp h χ, fun h ↦ ?_⟩
  rw [mem_fixedCocharacters_iff, eq_comm, ← AddEquiv.symm_apply_eq]
  refine Multiplicative.ofAdd.injective <| intDual_eq_of_eqOn_dense hS fun χ hχ ↦ ?_
  simp [h χ hχ]

section Basis

variable {ι : Type*} (b : Module.Basis ι ℤ (Additive (CharacterGroup k L H))) {e : Equiv.Perm ι}
  (he : e.IsCycleOn Set.univ) (hb : ∀ i, σ • (b i).toMul = (b (e i)).toMul)

include he hb

/-- If `σ` permutes a basis of the character group in one cycle, the fixed cocharacters are those
which take the same value on all members of the basis. -/
theorem _root_.Module.Basis.mem_fixedCocharacters_iff_of_isCycleOn
    {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔ ∀ i j, l.toAdd (b i) = l.toAdd (b j) := by
  have hS : Subgroup.closure (Additive.ofMul ⁻¹' Set.range b) = ⊤ := by
    rw [← AddSubgroup.toSubgroup'_closure, b.addSubgroupClosure_range_eq_top, map_top]
  have hl : l ∈ fixedCocharacters H σ ↔ ∀ i, l.toAdd (b (e i)) = l.toAdd (b i) := by
    rw [mem_fixedCocharacters_iff_of_closure_eq_top hS]
    refine ⟨fun h i ↦ by simpa [hb] using h (b i).toMul (by simp), ?_⟩
    rintro h χ ⟨i, hi⟩
    obtain rfl : (b i).toMul = χ := by rw [hi, toMul_ofMul]
    simpa [hb] using h i
  exact hl.trans ⟨fun h i j ↦ (he.2 (Set.mem_univ i) (Set.mem_univ j)).apply_eq_of_apply_eq
    (f := fun i ↦ l.toAdd (b i)) h, fun h i ↦ h _ _⟩

/-- If `σ` permutes a nonempty basis of the character group in one cycle, the group of fixed
cocharacters is infinite cyclic: a fixed cocharacter is given by its value on any one member `b i`
of the basis. -/
noncomputable def _root_.Module.Basis.fixedCocharactersMulEquivOfIsCycleOn (i : ι) :
    fixedCocharacters H σ ≃* Multiplicative ℤ where
  toFun l := .ofAdd ((l : Multiplicative (CocharacterGroup k L H)).toAdd (b i))
  invFun n := ⟨.ofAdd (b.constr ℤ fun _ ↦ n.toAdd),
    (b.mem_fixedCocharacters_iff_of_isCycleOn he hb).mpr fun _ _ ↦ by simp⟩
  left_inv l := Subtype.ext <| Multiplicative.toAdd.injective <| b.ext fun j ↦ by
    simpa using (b.mem_fixedCocharacters_iff_of_isCycleOn he hb).mp l.property i j
  right_inv n := by simp
  map_mul' l l' := by simp

@[simp]
theorem _root_.Module.Basis.fixedCocharactersMulEquivOfIsCycleOn_apply (i : ι)
    (l : fixedCocharacters H σ) :
    b.fixedCocharactersMulEquivOfIsCycleOn he hb i l =
      .ofAdd ((l : Multiplicative (CocharacterGroup k L H)).toAdd (b i)) :=
  (rfl)

/-- The fixed cocharacter which corresponds to `n` takes the value `n` on every member of the
basis. -/
@[simp]
theorem _root_.Module.Basis.toAdd_fixedCocharactersMulEquivOfIsCycleOn_symm_apply (i : ι)
    (n : Multiplicative ℤ) :
    ((b.fixedCocharactersMulEquivOfIsCycleOn he hb i).symm n :
        Multiplicative (CocharacterGroup k L H)).toAdd = b.constr ℤ fun _ ↦ n.toAdd :=
  (rfl)

end Basis

section Map

variable {H' H'' : Type*} [CommSemiring H'] [HopfAlgebra k H'] [CommSemiring H'']
  [HopfAlgebra k H'']

/-- The map on fixed cocharacters induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings, that
is, by a morphism of affine groups from `Spec H'` to `Spec H`. -/
noncomputable def _root_.BialgHom.fixedCocharactersMap (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    fixedCocharacters H' σ →* fixedCocharacters H σ :=
  (cocharacterMap L φ).toAddMonoidHom.toMultiplicative.fixedSubgroupMap <| MonoidHom.ext fun l ↦ by
    simp [cocharacterMap_cocharacterAut]

@[simp]
theorem _root_.BialgHom.toAdd_coe_fixedCocharactersMap (φ : H →ₐc[k] H')
    (l : fixedCocharacters H' σ) :
    (φ.fixedCocharactersMap σ l : Multiplicative (CocharacterGroup k L H)).toAdd =
      cocharacterMap L φ (l : Multiplicative (CocharacterGroup k L H')).toAdd :=
  -- `fixedCocharacters` is by definition a `fixedSubgroup`.
  (congrArg Multiplicative.toAdd (MonoidHom.coe_fixedSubgroupMap_apply _ _ l)).trans (by simp)

variable (H σ) in
/-- The identity of the coordinate ring induces the identity on fixed cocharacters. -/
@[simp]
theorem _root_.BialgHom.fixedCocharactersMap_id :
    (BialgHom.id k H).fixedCocharactersMap σ = MonoidHom.id _ :=
  MonoidHom.ext fun l ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by simp

/-- The map induced by a composite of morphisms of coordinate rings is the composite of the induced
maps, in the opposite order. -/
@[simp]
theorem _root_.BialgHom.fixedCocharactersMap_comp (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') :
    (ψ.comp φ).fixedCocharactersMap σ =
      (φ.fixedCocharactersMap σ).comp (ψ.fixedCocharactersMap σ) :=
  MonoidHom.ext fun l ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by simp

end Map

end Fixed

section Points

variable {k L H F A : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  [CommSemiring F] [Algebra k F] [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  [Algebra F A] [IsScalarTower k F A]
  (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L} {φ : A ≃ₐ[F] A}
  (hφ : ∀ x, φ (algebraMap L A x) = algebraMap L A (σ x))

section FixedCocharacterOfPoint

variable {o : Aˣ →* Multiplicative ℤ} (ho : o.comp (Units.map (φ : A →* A)) = o)

/-- **The fixed cocharacter of a rational point.** Let `φ` be an automorphism over `F` of an
`L`-algebra `A` which is semilinear over `σ`. For a `φ`-invariant homomorphism `o : Aˣ → ℤ`, the
cocharacter `χ ↦ o (χ(t))` of a point `t` of `T(F)` is fixed by `σ`. -/
noncomputable def fixedCocharacterOfPoint : WithConv (H →ₐ[k] F) →* fixedCocharacters H σ :=
  ((cocharacterOfPoint hsplit o).comp
    (AlgHom.mapValue (IsScalarTower.toAlgHom k F A))).codRestrict _ fun t ↦ by
    have h := toAdd_cocharacterOfPoint_mapValue_semilinear hsplit
      (f := (φ : A →ₐ[F] A).restrictScalars k) hφ ho
      (AlgHom.mapValue (IsScalarTower.toAlgHom k F A) t)
    have hcomp : ((φ : A →ₐ[F] A).restrictScalars k).comp (IsScalarTower.toAlgHom k F A) =
        IsScalarTower.toAlgHom k F A := AlgHom.ext fun x ↦ by simp
    rw [AlgHom.mapValue_mapValue, hcomp] at h
    exact mem_fixedCocharacters_iff.mpr h.symm

@[simp]
theorem coe_fixedCocharacterOfPoint (t : WithConv (H →ₐ[k] F)) :
    (fixedCocharacterOfPoint hsplit hφ ho t : Multiplicative (CocharacterGroup k L H)) =
      cocharacterOfPoint hsplit o (AlgHom.mapValue (IsScalarTower.toAlgHom k F A) t) := by
  simp only [fixedCocharacterOfPoint, MonoidHom.codRestrict_apply, MonoidHom.comp_apply]

/-- The fixed cocharacter of a rational point `t` is trivial exactly when `o (χ(t)) = 0` for every
character `χ`. -/
theorem fixedCocharacterOfPoint_eq_one_iff {t : WithConv (H →ₐ[k] F)} :
    fixedCocharacterOfPoint hsplit hφ ho t = 1 ↔ ∀ χ : CharacterGroup k L H,
      o (splitPointsMulEquiv A hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k F A) t) χ) = 1 := by
  rw [← OneMemClass.coe_eq_one, coe_fixedCocharacterOfPoint, cocharacterOfPoint_apply,
    ← MonoidHom.mem_ker, MonoidHom.mem_ker_toIntDual, MonoidHom.range_le_ker_iff]
  simp [MonoidHom.ext_iff]

/-- **Naturality of the fixed cocharacter of a rational point** in the group. -/
theorem fixedCocharacterOfPoint_mapDomain {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (ψ : H →ₐc[k] H')
    (t : WithConv (H' →ₐ[k] F)) :
    fixedCocharacterOfPoint hsplit hφ ho (BialgHom.mapDomain ψ t) =
      ψ.fixedCocharactersMap σ (fixedCocharacterOfPoint hsplit' hφ ho t) := by
  refine Subtype.ext (Multiplicative.toAdd.injective ?_)
  rw [coe_fixedCocharacterOfPoint, ← BialgHom.mapDomain_mapValue_apply,
    toAdd_cocharacterOfPoint_mapDomain hsplit hsplit', BialgHom.toAdd_coe_fixedCocharactersMap,
    coe_fixedCocharacterOfPoint]

end FixedCocharacterOfPoint

section RightInverse

variable [FaithfulSMul F A] (hF : {x : A | φ x = x} = Set.range (algebraMap F A))

include hφ hF in
/-- For a cocharacter `λ` fixed by `σ` and a unit `u` of the fixed ring `F` of `φ`, the point `λ(u)`
is rational over `F`. -/
theorem pointOfCocharacter_mem_range_mapValue (u : Fˣ) (l : fixedCocharacters H σ) :
    pointOfCocharacter hsplit (Units.map (algebraMap F A : F →* A) u) l ∈
      Set.range (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom k F A)) := by
  refine (AlgHom.mem_mrange_mapValue_iff_mapValue_eq (φ := IsScalarTower.toAlgHom k F A)
    (τ := (φ : A →ₐ[F] A).restrictScalars k) (FaithfulSMul.algebraMap_injective F A)
    (by simpa [Set.ext_iff] using hF)).mpr ?_
  have hu : Units.map ((φ : A →ₐ[F] A).restrictScalars k : A →* A)
      (Units.map (algebraMap F A : F →* A) u) = Units.map (algebraMap F A : F →* A) u :=
    Units.ext (by simp)
  rw [← ofAdd_toAdd l.val, mapValue_pointOfCocharacter_semilinear hsplit hφ, hu,
    mem_fixedCocharacters_iff.mp l.property]

/-- **The rational point `λ(u)`** for a cocharacter `λ` fixed by `σ` and a unit `u` of the fixed
ring `F` of `φ`. -/
noncomputable def pointOfFixedCocharacter (u : Fˣ) :
    fixedCocharacters H σ →* WithConv (H →ₐ[k] F) :=
  ((pointOfCocharacter hsplit (Units.map (algebraMap F A : F →* A) u)).comp
    (fixedCocharacters H σ).subtype).codLift (AlgHom.mapValue (IsScalarTower.toAlgHom k F A))
    (AlgHom.mapValue_injective (FaithfulSMul.algebraMap_injective F A))
    fun l ↦ by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact pointOfCocharacter_mem_range_mapValue hsplit hφ hF u l

/-- Over `A`, the rational point `λ(u)` is the point `λ(u)` of `T(A)`. -/
-- `simp↓`: rewrite before `AlgHom.mapValue_apply` expands the left-hand side.
@[simp↓]
theorem mapValue_pointOfFixedCocharacter (u : Fˣ) (l : fixedCocharacters H σ) :
    AlgHom.mapValue (IsScalarTower.toAlgHom k F A) (pointOfFixedCocharacter hsplit hφ hF u l) =
      pointOfCocharacter hsplit (Units.map (algebraMap F A : F →* A) u) l := by
  rw [pointOfFixedCocharacter, MonoidHom.comp_codLift_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

/-- **The section.** If `o u = 1`, the fixed cocharacter of the rational point `λ(u)` is `λ`. -/
@[simp]
theorem fixedCocharacterOfPoint_pointOfFixedCocharacter {o : Aˣ →* Multiplicative ℤ}
    (ho : o.comp (Units.map (φ : A →* A)) = o) {u : Fˣ}
    (hu : o (Units.map (algebraMap F A : F →* A) u) = .ofAdd 1) (l : fixedCocharacters H σ) :
    fixedCocharacterOfPoint hsplit hφ ho (pointOfFixedCocharacter hsplit hφ hF u l) = l :=
  Subtype.ext <| by
    rw [coe_fixedCocharacterOfPoint, mapValue_pointOfFixedCocharacter,
      cocharacterOfPoint_pointOfCocharacter hsplit hu]

/-- **Naturality of the rational point `λ(u)`** in the group: the image of `λ(u)` under a morphism
of affine groups is `λ'(u)`, for the image `λ'` of `λ`. -/
theorem mapDomain_pointOfFixedCocharacter {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (ψ : H →ₐc[k] H') (u : Fˣ)
    (l : fixedCocharacters H' σ) :
    BialgHom.mapDomain ψ (pointOfFixedCocharacter hsplit' hφ hF u l) =
      pointOfFixedCocharacter hsplit hφ hF u (ψ.fixedCocharactersMap σ l) := by
  apply AlgHom.mapValue_injective (H := H) (φ := IsScalarTower.toAlgHom k F A)
    (FaithfulSMul.algebraMap_injective F A)
  rw [← BialgHom.mapDomain_mapValue_apply, mapValue_pointOfFixedCocharacter,
    mapValue_pointOfFixedCocharacter]
  simpa only [ofAdd_toAdd, ← BialgHom.toAdd_coe_fixedCocharactersMap] using
    mapDomain_pointOfCocharacter hsplit hsplit' ψ (Units.map (algebraMap F A : F →* A) u)
      l.val.toAdd

end RightInverse

end Points

end TauCeti.MultiplicativeType
