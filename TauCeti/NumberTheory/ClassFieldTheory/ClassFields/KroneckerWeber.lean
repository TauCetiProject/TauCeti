/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.Global.Cyclotomic.RayClass

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.PrimePowerLevel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Kernel
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The norm group of `ℚ(ζ_n)/ℚ` and the Kronecker–Weber theorem

Let `F = ℚ(ζ_n)` be the `n`-th cyclotomic field. Its global Artin map is explicit: it is the ray
class map `C_ℚ → Cl_{(n)·∞}` followed by the identification
`GlobalNumberFields.ratModulusEquivGal n F : Cl_{(n)·∞} ≃* Gal(F/ℚ)`
(`ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient`), which sends the ray class of a
prime `p ∤ n` to the automorphism `ζ_n ↦ ζ_n ^ p`. Consequently the idele-class norm group
`N_{F/ℚ}(C_F)` is the ray subgroup of `(n)·∞` (`range_ideleClassNormMap_eq_raySubgroup_ratModulus`),
the modulus `(n)·∞` is admissible for `F/ℚ` (`isAdmissibleModulus_ratModulus`), and the
ray-class Artin map of `F/ℚ` at `(n)·∞` is `ratModulusEquivGal n F`
(`rayClassArtinMap_ratModulus`).

The comparison is made through the conductor: the global Artin map of `F/ℚ` factors through the
ray class group of some admissible modulus `(N)·∞` with `n ∣ N`, and on the ray classes of primes
`p ∤ N` both maps are arithmetic Frobenius at `p`, so they agree, because the ideal-theoretic Artin
map is determined by its values on primes.

The **Kronecker–Weber theorem** (`kroneckerWeber`) follows from the uniqueness half of the global
class-field correspondence. Norm groups detect embeddings of abelian extensions
(`range_ideleClassNormMap_le_iff_nonempty_algHom`), so a finite abelian extension `E/ℚ` embeds in
`ℚ(ζ_n)` exactly when the ray subgroup of `(n)·∞` lies in the norm group of `E`, that is, when the
conductor of `E/ℚ` divides `(n)·∞` (`nonempty_algHom_iff_abelianConductor_dvd_ratModulus`). The real
place imposes no condition, so this happens exactly when the absolute norm of the finite part of
the conductor divides `n` (`nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd`), and in
particular `E` embeds in the cyclotomic field of that level.

For characters of `G_ℚ` this says that a homomorphism `ψ` with open kernel and abelian values is
trivial on the kernel of the cyclotomic character mod the norm `n` of the finite conductor of the
field `E` it cuts out (`ker_localModularCyclotomicCharacter_le_fixingSubgroup`). The places
dividing `n` are exactly those ramified in `E` (`notMem_support_abelianConductor_iff`), and a
place is unramified in `E` exactly when its inertia groups lie in the kernel of `ψ`. So if the
kernel of `ψ` contains the inertia groups at every place outside `S`, the level `n` can be chosen
with all prime factors in `S`
(`exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le`).

For a prime `l` and `ψ` unramified outside `l`, the level is a power of `l`
(`exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le`). For
`ψ : G_ℚ → (ℤ/l)ˣ` the values of `ψ` have order dividing `l - 1`, prime to `l`, so the level can
be lowered to `l`
(`TauCeti.ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent`), and `ψ` factors
through the cyclotomic character `χ_l : G_ℚ → (ℤ/l)ˣ`. As `(ℤ/l)ˣ` is cyclic, `ψ` is a power
of `χ_l` (`exists_eq_localModularCyclotomicCharacter_pow`). This is the statement of class field
theory used in Faltings' proof of the Shafarevich conjecture to control the determinant of a
Galois-stable subgroup of `A[l]`.

## Main results

* `TauCeti.ClassFieldTheory.ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient`: the global
  Artin map of `ℚ(ζ_n)/ℚ` is the ray class map modulo `(n)·∞` followed by `ratModulusEquivGal`.
* `TauCeti.ClassFieldTheory.range_ideleClassNormMap_eq_raySubgroup_ratModulus`: the idele-class
  norm group of `ℚ(ζ_n)/ℚ` is the ray subgroup of `(n)·∞`.
* `TauCeti.ClassFieldTheory.isAdmissibleModulus_ratModulus`: `(n)·∞` is admissible for
  `ℚ(ζ_n)/ℚ`.
* `TauCeti.ClassFieldTheory.rayClassArtinMap_ratModulus`: the ray-class Artin map of `ℚ(ζ_n)/ℚ`
  at `(n)·∞` is `ratModulusEquivGal`.
* `IsPrimitiveRoot.rayClassField_ratModulus_eq_adjoin` and
  `TauCeti.ClassFieldTheory.isCyclotomicExtension_rayClassField_ratModulus` identify the ray
  class field of `(n)·∞` with the full cyclotomic field of level `n`.
* `TauCeti.ClassFieldTheory.nonempty_algHom_iff_abelianConductor_dvd_ratModulus`: a finite abelian
  extension `E/ℚ` embeds in `ℚ(ζ_n)` exactly when its conductor divides `(n)·∞`.
* `TauCeti.ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd` and
  `TauCeti.ClassFieldTheory.nonempty_algHom_cyclotomicField_iff`: it embeds in `ℚ(ζ_n)` exactly
  when the absolute norm of the finite part of its conductor divides `n`.
* `TauCeti.ClassFieldTheory.kroneckerWeber`: every finite abelian extension of `ℚ` embeds in a
  cyclotomic field.
* `TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker`: the same for
  characters of `G_ℚ`: one with open kernel and abelian values factors through the cyclotomic
  character mod some `n`.
* `TauCeti.ClassFieldTheory.ker_localModularCyclotomicCharacter_le_fixingSubgroup`: a finite
  abelian extension `E ⊆ ℚ^alg` whose finite conductor divides `n` is fixed by the kernel of the
  cyclotomic character mod `n`.
* `TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le`:
  a character of `G_ℚ` unramified outside a set `S` of places factors through the cyclotomic
  character mod some `n` whose prime factors are norms of places in `S`.
* `TauCeti.ClassFieldTheory.exists_eq_localModularCyclotomicCharacter_pow`: a continuous
  character `G_ℚ → (ℤ/l)ˣ` unramified outside `l` is a power of the cyclotomic character mod `l`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Example 3.11, and Chapter VIII,
  Theorem 3.4.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, Theorem 7.7 and Corollary 7.8.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), §6, proof of Satz 6, p. 364, for the characters mod `l` unramified outside `l`.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields

/-! ### The global Artin map of `ℚ(ζ_n)/ℚ` -/

section Cyclotomic

variable (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]

/-- On the ray class group of an admissible multiple `𝔫` of `(n)·∞`, the ray-class Artin map of
`ℚ(ζ_n)/ℚ` is the transition map to `(n)·∞` followed by `ratModulusEquivGal`: on ideals both are
the ideal-theoretic Artin map. -/
private theorem rayClassArtinMap_eq_ratModulusEquivGal_classMap [IsAbelianGalois ℚ F]
    {𝔫 : Modulus ℚ} (h : IsAdmissibleModulus ℚ F 𝔫) (hd : ratModulus n (NeZero.ne n) ∣ 𝔫)
    (c : RayClassGroup 𝔫) :
    rayClassArtinMap 𝔫 h c = ratModulusEquivGal n F (classMap hd c) := by
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔫 c
  rw [rayClassArtinMap_rayClassMk, NumberFieldArithmetic.artinHomAway_mono _ _
      (fun _ hv Q _ _ ↦ isUnramifiedAt_of_notMem_ratModulus_support n F hv Q) _
      (Modulus.support_mono hd),
    ← ratModulusEquivGal_comp_rayClassMk n F, MonoidHom.comp_apply, MonoidHom.comp_apply,
    classMap_rayClassMk, MonoidHom.coe_ofClass]

/-- **The global Artin map of `ℚ(ζ_n)/ℚ` is explicit**: the Artin symbol of an idele class is the
image under `ratModulusEquivGal` of its ray class modulo `(n)·∞`. -/
theorem ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient [IsAbelianGalois ℚ F]
    (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    ideleClassArtinMap ℚ F c =
      ratModulusEquivGal n F (rayClassQuotient (ratModulus n (NeZero.ne n)) c) := by
  -- Pass to a modulus `(N n)·∞` that is admissible, being a multiple of the conductor.
  obtain ⟨N, hN, hdvd⟩ : ∃ (N : ℕ) (hN : N ≠ 0), abelianConductor ℚ F ∣ ratModulus N hN :=
    ⟨_, _, dvd_ratModulus_absNorm _⟩
  have hNn : N * n ≠ 0 := mul_ne_zero hN (NeZero.ne n)
  have h : IsAdmissibleModulus ℚ F (ratModulus (N * n) hNn) :=
    (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr
      (Modulus.dvd_trans hdvd (ratModulus_dvd_ratModulus_iff.mpr (dvd_mul_right N n)))
  rw [← rayClassArtinMap_rayClassQuotient h,
    rayClassArtinMap_eq_ratModulusEquivGal_classMap n F h
      (ratModulus_dvd_ratModulus_iff.mpr (dvd_mul_left n N)),
    classMap_rayClassQuotient]

/-- **The norm group of `ℚ(ζ_n)/ℚ` is the ray subgroup of `(n)·∞`**: an idele class of `ℚ` is a
norm from `ℚ(ζ_n)` exactly when it satisfies the congruence and sign conditions of `(n)·∞`. -/
theorem range_ideleClassNormMap_eq_raySubgroup_ratModulus :
    (ideleClassNormMap ℚ F : IdeleClassGroup (𝓞 F) F →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
      raySubgroup (ratModulus n (NeZero.ne n)) := by
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ F
  ext c
  rw [← ker_ideleClassArtinMap, ← ker_rayClassQuotient, MonoidHom.mem_ker, MonoidHom.mem_ker,
    ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient n F, MulEquiv.map_eq_one_iff]

/-- **The modulus `(n)·∞` is admissible for `ℚ(ζ_n)/ℚ`**: the conductor of `ℚ(ζ_n)/ℚ` divides
`(n)·∞`. -/
theorem isAdmissibleModulus_ratModulus : IsAdmissibleModulus ℚ F (ratModulus n (NeZero.ne n)) :=
  isAdmissibleModulus_iff.mpr (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F).ge

/-- **Ray-class reciprocity for `ℚ(ζ_n)/ℚ`**: the ray-class Artin map at `(n)·∞` is the
identification `ratModulusEquivGal` of the ray class group with `Gal(ℚ(ζ_n)/ℚ)`. -/
@[simp]
theorem rayClassArtinMap_ratModulus [IsAbelianGalois ℚ F]
    (c : RayClassGroup (ratModulus n (NeZero.ne n))) :
    rayClassArtinMap _ (isAdmissibleModulus_ratModulus n F) c = ratModulusEquivGal n F c := by
  rw [rayClassArtinMap_eq_ratModulusEquivGal_classMap n F _ (Modulus.dvd_refl _),
    classMap_refl_apply]

open _root_.IntermediateField in
/-- Including the real place gives the full cyclotomic field. -/
theorem _root_.IsPrimitiveRoot.rayClassField_ratModulus_eq_adjoin {N : ℕ} [NeZero N]
    {ζ : SeparableClosure ℚ} (hζ : IsPrimitiveRoot ζ N) :
    rayClassField (ratModulus N (NeZero.ne N)) = ℚ⟮ζ⟯ := by
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {N} ℚ _
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ ℚ⟮ζ⟯
  symm
  rw [← fieldRange_val ℚ⟮ζ⟯, fieldRange_eq_rayClassField_iff]
  exact range_ideleClassNormMap_eq_raySubgroup_ratModulus N _

/-- The ray field including the real place is cyclotomic of the specified level. -/
instance isCyclotomicExtension_rayClassField_ratModulus (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (rayClassField (ratModulus N (NeZero.ne N))) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) N
  rw [hζ.rayClassField_ratModulus_eq_adjoin]
  exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- The ray class field of `(N)·∞` contains every `N`-th root of unity. -/
theorem mem_rayClassField_ratModulus_of_pow_eq_one {N : ℕ} [NeZero N]
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ N = 1) :
    ζ ∈ rayClassField (ratModulus N (NeZero.ne N)) :=
  IsCyclotomicExtension.mem_of_pow_eq_one {N}
    (rayClassField (ratModulus N (NeZero.ne N))).toSubalgebra
    (h := isCyclotomicExtension_rayClassField_ratModulus N) (Set.mem_singleton N) (NeZero.ne N) hζ

end Cyclotomic

/-! ### The cyclotomic fields containing an abelian extension -/

section Level

variable (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] (n : ℕ) [NeZero n]

/-- **A finite abelian extension `E/ℚ` embeds in `ℚ(ζ_n)` exactly when its conductor divides
`(n)·∞`**: the norm group of `ℚ(ζ_n)` is the ray subgroup of `(n)·∞`, and norm groups detect
embeddings of abelian extensions. -/
theorem nonempty_algHom_iff_abelianConductor_dvd_ratModulus (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {n} ℚ F] :
    Nonempty (E →ₐ[ℚ] F) ↔ abelianConductor ℚ E ∣ ratModulus n (NeZero.ne n) := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  exact nonempty_algHom_iff_abelianConductor_dvd_of_range_eq E
    (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F)

/-- **A finite abelian extension `E/ℚ` embeds in `ℚ(ζ_n)` exactly when the absolute norm of the
finite part of its conductor divides `n`.** -/
theorem nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {n} ℚ F] :
    Nonempty (E →ₐ[ℚ] F) ↔ Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n := by
  rw [nonempty_algHom_iff_abelianConductor_dvd_ratModulus E n F, dvd_ratModulus_iff]

/-- **A finite abelian extension `E/ℚ` embeds in `CyclotomicField n ℚ` exactly when the absolute
norm of the finite part of its conductor divides `n`.** -/
theorem nonempty_algHom_cyclotomicField_iff :
    Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ) ↔
      Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n := by
  -- Instance search finds `Algebra ℚ (CyclotomicField n ℚ)` through the `ℚ`-algebra structure of
  -- a characteristic-zero field, so the cyclotomic instance is supplied explicitly.
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E n _

end Level

/-! ### The Kronecker–Weber theorem -/

/-- **The Kronecker–Weber theorem**: every finite abelian extension of `ℚ` embeds in a cyclotomic
field `ℚ(ζ_n)`. -/
theorem kroneckerWeber (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ) := by
  have hf := NeZero.ne (Ideal.absNorm (abelianConductor ℚ E).finitePart)
  exact ⟨_, hf, (nonempty_algHom_cyclotomicField_iff E _).mpr dvd_rfl⟩

open _root_.IntermediateField in
/-- **A finite abelian subextension of `ℚ^alg` lies in `ℚ(ζ_n)` when its conductor divides `n`.**
If the absolute norm of the finite part of the conductor of a finite abelian extension
`E ⊆ ℚ^alg` of `ℚ` divides `n`, then `G_E` contains the kernel of the cyclotomic character
mod `n`. -/
theorem ker_localModularCyclotomicCharacter_le_fixingSubgroup
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField E] [IsAbelianGalois ℚ E] {n : ℕ}
    [NeZero n] (hn : Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n) :
    (localModularCyclotomicCharacter ℚ n).ker ≤ E.fixingSubgroup := by
  -- `E` embeds in `ℚ(ζ_n)`, a copy of which is `ℚ(ζ) ⊆ ℚ^alg` for a primitive `n`-th root of
  -- unity `ζ`; as `E` is normal, the embedding maps `E` onto itself, so `E ≤ ℚ(ζ)`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  -- As in `nonempty_algHom_cyclotomicField_iff`, the cyclotomic instance is supplied explicitly.
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨f⟩ := (nonempty_algHom_cyclotomicField_iff E n).mpr hn
  let g : E →ₐ[ℚ] AlgebraicClosure ℚ := ℚ⟮ζ⟯.val.comp
    ((IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) ℚ⟮ζ⟯).toAlgHom.comp f)
  have hle : E ≤ ℚ⟮ζ⟯ := by
    rw [← AlgHom.fieldRange_of_normal g]
    rintro _ ⟨x, rfl⟩
    exact SetLike.coe_mem _
  rw [ker_localModularCyclotomicCharacter_eq_fixingSubgroup ℚ hζ]
  exact fixingSubgroup_antitone hle

open _root_.IntermediateField in
/-- **The Kronecker–Weber theorem for characters of `G_ℚ` with restricted ramification.** Let
`ψ` be a homomorphism from the absolute Galois group of `ℚ` to a commutative group, with open
kernel, whose kernel contains the inertia groups at every finite place outside a set `S`. Then
`ψ` is trivial on the kernel of the cyclotomic character mod some `n ≠ 0` all of whose prime
factors are the norms of places in `S`: it factors through `G_ℚ → (ℤ/n)ˣ`. -/
theorem exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le {A : Type*}
    [CommGroup A] (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hS : ∀ v ∉ S, ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ n : ℕ, ∃ _ : NeZero n, (∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ∣ n → v ∈ S) ∧
      (localModularCyclotomicCharacter ℚ n).ker ≤ ψ.ker := by
  -- The field `E` cut out by `ψ` is a finite abelian extension of `ℚ` inside `ℚ^alg`, and the
  -- level is the norm of its conductor.
  have hclosed := Subgroup.isClosed_of_isOpen _ hψ
  let E := fixedField ψ.ker
  have hfix : E.fixingSubgroup = ψ.ker := InfiniteGalois.fixingSubgroup_fixedField ⟨ψ.ker, hclosed⟩
  have : IsAbelianGalois ℚ E := isAbelianGalois_fixedField_ker ψ hclosed
  have : FiniteDimensional ℚ E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hfix]; exact hψ)
  have : NumberField E := { }
  refine ⟨_, inferInstance, fun v hv ↦ ?_,
    hfix ▸ ker_localModularCyclotomicCharacter_le_fixingSubgroup E dvd_rfl⟩
  -- A place outside `S` is unramified in `E`, so it does not divide the conductor of `E`.
  by_contra hvS
  refine notMem_support_abelianConductor_iff.2 ?_ (mem_support_rat_iff.2 hv)
  refine (NumberField.Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).1 ?_
  exact (GaloisRep.forall_inertiaGroup_le_fixingSubgroup_iff E v).1
    fun Q hQ hQv ↦ hfix ▸ hS v hvS Q hQ hQv

/-- **The Kronecker–Weber theorem for characters of `G_ℚ`.** A homomorphism `ψ` from the absolute
Galois group of `ℚ` to a commutative group, with open kernel, is trivial on the kernel of the
cyclotomic character mod some `n ≠ 0`: it factors through `G_ℚ → (ℤ/n)ˣ`. -/
theorem exists_ker_localModularCyclotomicCharacter_le_ker {A : Type*} [CommGroup A]
    (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ))) :
    ∃ n : ℕ, ∃ _ : NeZero n, (localModularCyclotomicCharacter ℚ n).ker ≤ ψ.ker := by
  obtain ⟨n, hn, -, h⟩ := exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le ψ hψ
    Set.univ fun v hv ↦ absurd (Set.mem_univ v) hv
  exact ⟨n, hn, h⟩

/-- **Characters of `G_ℚ` unramified outside `l` factor through the cyclotomic character mod a
power of `l`.** For `l ≠ 0`, a homomorphism `ψ` from the absolute Galois group of `ℚ` to a
commutative group, with open kernel, whose kernel contains the inertia groups at every finite place
of `ℚ` of norm other than `l`, is trivial on the kernel of the cyclotomic character mod `l ^ a` for
some `a`. This is of interest for prime `l`: otherwise `ψ` is unramified everywhere and `a = 0`
works. -/
theorem exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le {A : Type*}
    [CommGroup A] {l : ℕ} [NeZero l] (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ≠ l →
      ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
        Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ a : ℕ, (localModularCyclotomicCharacter ℚ (l ^ a)).ker ≤ ψ.ker := by
  obtain ⟨n, _, hnS, hn⟩ := exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le
    ψ hψ {v | Ideal.absNorm v.asIdeal = l} hram
  obtain ⟨a, rfl⟩ : ∃ a, n = l ^ a := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne n)
    fun {p} hp hpn ↦ by
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      rw [← hv]
      exact hnS v (hv ▸ hpn)⟩
  exact ⟨a, hn⟩

/-- **Characters mod `l` of `G_ℚ` unramified outside `l` are powers of the cyclotomic
character.** For a prime `l`, a continuous homomorphism `ψ : G_ℚ → (ℤ/l)ˣ` whose kernel contains
the inertia groups at every finite place of `ℚ` other than `l` is a power of the cyclotomic
character mod `l`. -/
theorem exists_eq_localModularCyclotomicCharacter_pow {l : ℕ} [Fact l.Prime]
    (ψ : Field.absoluteGaloisGroup ℚ →* (ZMod l)ˣ) (hψ : Continuous ψ)
    (hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ≠ l →
      ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
        Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ k : ℕ, ψ = localModularCyclotomicCharacter ℚ l ^ k := by
  have hl : l.Prime := Fact.out
  -- By Kronecker–Weber, `ψ` is trivial on the kernel of `χ_{l ^ a}` for some `a`.
  obtain ⟨a, hn⟩ := exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le ψ
    (hψ.isOpen_preimage {1} (isOpen_discrete _)) hram
  -- Hence on the kernel of `χ_{l ^ (a + 1)}`, and, its values having order prime to `l`, on the
  -- kernel of `χ_l`.
  have hker : (localModularCyclotomicCharacter ℚ (l ^ (a + 1))).ker ≤ ψ.ker :=
    fun σ hσ ↦ hn <| by
      have hdvd : l ^ a ∣ l ^ (a + 1) := pow_dvd_pow l a.le_succ
      rw [MonoidHom.mem_ker, ← unitsMap_localModularCyclotomicCharacter ℚ hdvd, hσ, map_one]
  have hexp : (Monoid.exponent (ZMod l)ˣ).Coprime l :=
    Nat.Coprime.coprime_dvd_left (ZMod.card_units l ▸ Group.exponent_dvd_card)
      ((Nat.coprime_self_sub_left hl.one_lt.le).2 (Nat.coprime_one_left l))
  have hψl := ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent hexp hker
  -- `χ_l` maps onto the cyclic group `(ℤ/l)ˣ`, so `ψ` is an integer power of `χ_l`, and `χ_l`
  -- has finite order.
  obtain ⟨k, hk⟩ := MonoidHom.exists_eq_zpow_of_ker_le
    (surjective_localModularCyclotomicCharacter_rat l) hψl
  have hfin : IsOfFinOrder (localModularCyclotomicCharacter ℚ l) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (ZMod l)ˣ, Nat.card_pos,
      MonoidHom.ext fun σ ↦ by simp⟩
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).1 (hfin.mem_powers_iff_mem_zpowers.2 ⟨k, hk.symm⟩)
  exact ⟨n, hn.symm⟩

end TauCeti.ClassFieldTheory
