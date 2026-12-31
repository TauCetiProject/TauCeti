/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Order.CompactlyGenerated

/-!
# The decomposition of a Lie module by generalized infinitesimal characters

Let `M` be a module over a Lie algebra `L` over a commutative ring `R`, and let `Z = Z(U(L))` be the
centre of the universal enveloping algebra. For a character `χ : Z →ₐ[R] R`, the generalized
`χ`-eigenspace `M_χ` consists of the vectors killed by some power of `ker χ`
(`TauCeti.UniversalEnvelopingAlgebra.generalizedCharacter`). This file is about the modules that are
the sum of their generalized eigenspaces, `⨆ χ, M_χ = ⊤`. They are closed under quotients and sums.

If `R` is a domain and `M` has no `R`-torsion, then the `M_χ` are independent, so the sum is direct.
A homomorphism of Lie modules restricts to the `χ`-parts. If `R` is a domain, passing to the
`χ`-part preserves the exactness of `M → N → P` when `M` is the sum of its generalized eigenspaces
and `N` has no `R`-torsion.

Over a field, a vector lies in `⨆ χ, M_χ` exactly when a finite product of kernels of characters
kills it. So over a field the modules with `⨆ χ, M_χ = ⊤` are also closed under submodules. An
extension of two of them need not be of this kind, but it is if a finite product of kernels kills
the submodule.

## Main definitions

* `LieModuleHom.generalizedCharacterMap`: the restriction of a homomorphism of Lie modules to the
  generalized `χ`-eigenspaces.
* `LieModuleEquiv.generalizedCharacterEquiv`: the restriction of an isomorphism of Lie modules to
  the generalized `χ`-eigenspaces.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.mem_generalizedCharacter_iff_mem_primaryComponent`: for a
  `U(L)`-module structure compatible with the Lie action, `M_χ` is the `ker χ`-primary component of
  `M` as a module over the centre.
* `TauCeti.UniversalEnvelopingAlgebra.iSupIndep_generalizedCharacter`: over a domain, the
  generalized eigenspaces of the centre in a torsion-free module are independent.
* `TauCeti.UniversalEnvelopingAlgebra.isInternal_generalizedCharacter`: over a domain, if they span
  a torsion-free module, it is their direct sum.
* `LieModuleHom.generalizedCharacterMap_surjective`, `LieModuleHom.generalizedCharacterMap_exact`:
  over a domain, on modules that are the sum of their generalized eigenspaces, passing to the
  `χ`-part preserves surjections onto torsion-free modules and exact sequences whose middle term is
  torsion-free.
* `TauCeti.UniversalEnvelopingAlgebra.mem_iSup_generalizedCharacter_iff`: over a field, the vectors
  in the sum of the generalized eigenspaces are those killed by a finite product of kernels of
  characters.
* `TauCeti.UniversalEnvelopingAlgebra.generalizedCharacter_eq_bot_of_forall_mem_prod`,
  `TauCeti.UniversalEnvelopingAlgebra.finite_setOf_generalizedCharacter_ne_bot_of_forall_mem_prod`:
  if a finite product of kernels of characters kills `M`, only the characters in the product have
  nonzero generalized eigenspaces.
* `TauCeti.UniversalEnvelopingAlgebra.iSup_generalizedCharacter_eq_top_of_injective`,
  `TauCeti.UniversalEnvelopingAlgebra.iSup_generalizedCharacter_eq_top_of_surjective`,
  `TauCeti.UniversalEnvelopingAlgebra.iSup_generalizedCharacter_eq_top_of_iSup_range_eq_top`,
  `TauCeti.UniversalEnvelopingAlgebra.iSup_generalizedCharacter_eq_top_of_exact`: closure under
  submodules (over a field), quotients, sums and certain extensions.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  Chapter 1.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open Module

universe u v w x y

section CommRing

variable {R : Type u} {L : Type v} {M : Type w} {N : Type x} {P : Type y}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-! ### Primary components -/

/-- **A generalized eigenspace of the centre is a primary component.** For a `U(L)`-module structure
on `M` compatible with the `R`-structure and with the Lie action, the generalized `χ`-eigenspace is
the `ker χ`-primary component of `M` as a module over the centre. -/
theorem mem_generalizedCharacter_iff_mem_primaryComponent
    [Module (_root_.UniversalEnvelopingAlgebra R L) M]
    [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) M]
    (hcompat : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆)
    {χ : Subalgebra.center R U →ₐ[R] R} {m : M} :
    m ∈ generalizedCharacter R L M χ ↔
      m ∈ (RingHom.ker (χ : Subalgebra.center R U →+* R)).primaryComponent M := by
  simp [Ideal.primaryComponent_mem, Submodule.mem_torsionBySet_iff, Subalgebra.smul_def,
    representation_apply_eq_smul hcompat]

/-! ### Independence -/

section Independence

variable [IsDomain R] [IsTorsionFree R M]

/-- **Over a domain, the generalized eigenspaces of the centre in a torsion-free Lie module are
independent.** -/
theorem iSupIndep_generalizedCharacter :
    iSupIndep fun χ : Subalgebra.center R U →ₐ[R] R ↦ generalizedCharacter R L M χ := by
  rw [← LieSubmodule.iSupIndep_toSubmodule]
  refine ((End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun z : Subalgebra.center R U ↦ centralAction R L M z) fun z w φ ↦
      End.mapsTo_maxGenEigenspace_of_comm ((Commute.all w z).map (centralAction R L M)) φ).comp
        DFunLike.coe_injective).mono fun χ m hm ↦ ?_
  obtain ⟨n, hn⟩ := mem_generalizedCharacter.mp hm
  refine (End.mem_iInf_maxGenEigenspace_iff _ _ _).mpr fun z ↦ ⟨n, ?_⟩
  have hz : z - algebraMap R _ (χ z) ∈ RingHom.ker (χ : Subalgebra.center R U →+* R) := by
    simp [RingHom.mem_ker]
  simpa [Algebra.algebraMap_eq_smul_one] using hn _ (Ideal.pow_mem_pow hz n)

/-- Over a domain, generalized eigenspaces of the centre in a torsion-free Lie module for distinct
characters meet only in zero. -/
theorem disjoint_generalizedCharacter {χ ψ : Subalgebra.center R U →ₐ[R] R} (h : χ ≠ ψ) :
    Disjoint (generalizedCharacter R L M χ) (generalizedCharacter R L M ψ) :=
  iSupIndep_generalizedCharacter.pairwiseDisjoint h

/-- Over a domain, a torsion-free Lie module that is the sum of the generalized eigenspaces of the
centre is their direct sum. -/
theorem isInternal_generalizedCharacter [DecidableEq (Subalgebra.center R U →ₐ[R] R)]
    (h : ⨆ χ, generalizedCharacter R L M χ = ⊤) :
    DirectSum.IsInternal fun χ : Subalgebra.center R U →ₐ[R] R ↦
      (generalizedCharacter R L M χ).toSubmodule :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr iSupIndep_generalizedCharacter)
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr h)

/-- Over a domain, a torsion-free generalized `χ`-finite module has no generalized eigenvectors for
another character. -/
theorem IsGeneralizedCharacterFinite.generalizedCharacter_eq_bot
    {χ ψ : Subalgebra.center R U →ₐ[R] R} (h : IsGeneralizedCharacterFinite R L M χ)
    (hne : ψ ≠ χ) : generalizedCharacter R L M ψ = ⊥ := by
  have hd := disjoint_generalizedCharacter (M := M) hne
  rwa [isGeneralizedCharacterFinite_iff_generalizedCharacter_eq_top.mp h, disjoint_top] at hd

end Independence

/-- A generalized `χ`-finite module is the sum of the generalized eigenspaces of the centre. -/
theorem IsGeneralizedCharacterFinite.iSup_generalizedCharacter_eq_top
    {χ : Subalgebra.center R U →ₐ[R] R} (h : IsGeneralizedCharacterFinite R L M χ) :
    ⨆ ψ, generalizedCharacter R L M ψ = ⊤ :=
  eq_top_iff.mpr <| (isGeneralizedCharacterFinite_iff_generalizedCharacter_eq_top.mp h).ge.trans
    (le_iSup _ χ)

/-! ### Homomorphisms -/

/-- The restriction of a homomorphism of Lie modules to the generalized `χ`-eigenspaces of the
centre. -/
noncomputable def _root_.LieModuleHom.generalizedCharacterMap (f : M →ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) :
    generalizedCharacter R L M χ →ₗ⁅R,L⁆ generalizedCharacter R L N χ :=
  (f.comp (generalizedCharacter R L M χ).incl).codRestrict (generalizedCharacter R L N χ)
    fun m ↦ f.map_generalizedCharacter_le χ (LieSubmodule.mem_map_of_mem m.property)

/-- The restriction of `f` to the generalized `χ`-eigenspaces of the centre sends `m` to `f m`. -/
@[simp]
theorem _root_.LieModuleHom.coe_generalizedCharacterMap_apply (f : M →ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) (m : generalizedCharacter R L M χ) :
    (f.generalizedCharacterMap χ m : N) = f m :=
  (rfl)

/-- The identity restricts to the identity on the generalized `χ`-eigenspace of the centre. -/
@[simp]
theorem _root_.LieModuleHom.generalizedCharacterMap_id (χ : Subalgebra.center R U →ₐ[R] R) :
    (LieModuleHom.id : M →ₗ⁅R,L⁆ M).generalizedCharacterMap χ = LieModuleHom.id := by
  ext
  simp

/-- Restriction to the generalized `χ`-eigenspaces of the centre is compatible with composition. -/
theorem _root_.LieModuleHom.generalizedCharacterMap_comp (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) :
    (g.comp f).generalizedCharacterMap χ =
      (g.generalizedCharacterMap χ).comp (f.generalizedCharacterMap χ) := by
  ext
  simp

/-- An injective homomorphism is injective on the generalized `χ`-eigenspaces of the centre. -/
theorem _root_.LieModuleHom.generalizedCharacterMap_injective {f : M →ₗ⁅R,L⁆ N}
    (hf : Function.Injective f) (χ : Subalgebra.center R U →ₐ[R] R) :
    Function.Injective (f.generalizedCharacterMap χ) := by
  intro m m' h
  refine Subtype.ext (hf ?_)
  simpa only [LieModuleHom.coe_generalizedCharacterMap_apply] using congrArg Subtype.val h

/-- **An isomorphism of Lie modules restricts to the generalized `χ`-eigenspaces of the centre.** -/
noncomputable def _root_.LieModuleEquiv.generalizedCharacterEquiv (e : M ≃ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) :
    generalizedCharacter R L M χ ≃ₗ⁅R,L⁆ generalizedCharacter R L N χ :=
  { e.toLieModuleHom.generalizedCharacterMap χ with
    invFun := e.symm.toLieModuleHom.generalizedCharacterMap χ
    left_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m)
    right_inv := fun n ↦ Subtype.ext (e.apply_symm_apply n) }

/-- The restriction of `e` to the generalized `χ`-eigenspaces of the centre sends `m` to `e m`. -/
@[simp]
theorem _root_.LieModuleEquiv.coe_generalizedCharacterEquiv_apply (e : M ≃ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) (m : generalizedCharacter R L M χ) :
    (e.generalizedCharacterEquiv χ m : N) = e m :=
  (rfl)

/-- The restriction of `e` to the generalized `χ`-eigenspaces of the centre is, as a homomorphism,
the restriction `LieModuleHom.generalizedCharacterMap` of `e`. -/
@[simp]
theorem _root_.LieModuleEquiv.toLieModuleHom_generalizedCharacterEquiv (e : M ≃ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) :
    (e.generalizedCharacterEquiv χ).toLieModuleHom = e.toLieModuleHom.generalizedCharacterMap χ :=
  (rfl)

/-- The inverse of the restriction of `e` to the generalized `χ`-eigenspaces of the centre is the
restriction of `e.symm`. -/
@[simp]
theorem _root_.LieModuleEquiv.generalizedCharacterEquiv_symm (e : M ≃ₗ⁅R,L⁆ N)
    (χ : Subalgebra.center R U →ₐ[R] R) :
    (e.generalizedCharacterEquiv χ).symm = e.symm.generalizedCharacterEquiv χ :=
  (rfl)

/-- Over a domain, if `N` is torsion-free, the generalized `χ`-eigenvectors in the image of
`⨆ ψ, M_ψ` are the images of the generalized `χ`-eigenvectors. -/
theorem _root_.LieModuleHom.generalizedCharacter_inf_map_iSup [IsDomain R] [IsTorsionFree R N]
    (f : M →ₗ⁅R,L⁆ N) (χ : Subalgebra.center R U →ₐ[R] R) :
    generalizedCharacter R L N χ ⊓ (⨆ ψ, generalizedCharacter R L M ψ).map f =
      (generalizedCharacter R L M χ).map f := by
  simpa only [LieSubmodule.map_iSup, iSup_iSup_eq_left] using
    iSupIndep_generalizedCharacter.iSup₂_inf_iSup_eq_iSup₂ f.map_generalizedCharacter_le (· = χ)

/-- Let `R` be a domain, `M` the sum of its generalized eigenspaces for the centre and `N`
torsion-free. A generalized `χ`-eigenvector in the image of a homomorphism `M → N` is the image of a
generalized `χ`-eigenvector. -/
theorem _root_.LieModuleHom.mem_range_generalizedCharacterMap_iff [IsDomain R] [IsTorsionFree R N]
    {f : M →ₗ⁅R,L⁆ N} (h : ⨆ ψ, generalizedCharacter R L M ψ = ⊤)
    {χ : Subalgebra.center R U →ₐ[R] R} {n : generalizedCharacter R L N χ} :
    n ∈ (f.generalizedCharacterMap χ).range ↔ (n : N) ∈ f.range := by
  have hmap := f.generalizedCharacter_inf_map_iSup χ
  rw [h, LieModuleHom.map_top] at hmap
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := (LieModuleHom.mem_range _ _).mp hn
    exact (LieModuleHom.mem_range _ _).mpr ⟨m, by simp⟩
  · obtain ⟨m, hm, hmn⟩ := (LieSubmodule.mem_map _).mp <|
      hmap.le ((LieSubmodule.mem_inf _ _ _).mpr ⟨n.property, hn⟩)
    exact (LieModuleHom.mem_range _ _).mpr ⟨⟨m, hm⟩, Subtype.ext (by simpa using hmn)⟩

/-- Over a domain, a surjection from a Lie module that is the sum of its generalized eigenspaces for
the centre onto a torsion-free Lie module is surjective on every generalized eigenspace. -/
theorem _root_.LieModuleHom.generalizedCharacterMap_surjective [IsDomain R] [IsTorsionFree R N]
    {f : M →ₗ⁅R,L⁆ N} (hf : Function.Surjective f) (h : ⨆ ψ, generalizedCharacter R L M ψ = ⊤)
    (χ : Subalgebra.center R U →ₐ[R] R) : Function.Surjective (f.generalizedCharacterMap χ) :=
  fun _ ↦ (LieModuleHom.mem_range _ _).mp <|
    (LieModuleHom.mem_range_generalizedCharacterMap_iff h).mpr <|
      (LieModuleHom.mem_range _ _).mpr (hf _)

/-- **Taking the generalized `χ`-eigenspace of the centre is exact**: over a domain, if `M → N → P`
is exact, `M` is the sum of its generalized eigenspaces and `N` is torsion-free, then
`M_χ → N_χ → P_χ` is exact. -/
theorem _root_.LieModuleHom.generalizedCharacterMap_exact [IsDomain R] [IsTorsionFree R N]
    {f : M →ₗ⁅R,L⁆ N} {g : N →ₗ⁅R,L⁆ P} (hfg : Function.Exact f g)
    (h : ⨆ ψ, generalizedCharacter R L M ψ = ⊤) (χ : Subalgebra.center R U →ₐ[R] R) :
    Function.Exact (f.generalizedCharacterMap χ) (g.generalizedCharacterMap χ) := by
  intro n
  rw [Subtype.ext_iff, LieModuleHom.coe_generalizedCharacterMap_apply, LieSubmodule.coe_zero, hfg n]
  exact (LieModuleHom.mem_range _ _).symm.trans <|
    (LieModuleHom.mem_range_generalizedCharacterMap_iff h).symm.trans (LieModuleHom.mem_range _ _)

/-! ### Sums and quotients -/

/-- A Lie module that is the sum of images of modules, each the sum of its generalized eigenspaces
for the centre, is the sum of its own. -/
theorem iSup_generalizedCharacter_eq_top_of_iSup_range_eq_top {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, LieRingModule L (M i)]
    [∀ i, LieModule R L (M i)] {f : ∀ i, M i →ₗ⁅R,L⁆ N} (hf : ⨆ i, (f i).range = ⊤)
    (h : ∀ i, ⨆ χ, generalizedCharacter R L (M i) χ = ⊤) :
    ⨆ χ, generalizedCharacter R L N χ = ⊤ := by
  rw [eq_top_iff, ← hf, iSup_le_iff]
  intro i
  rw [← LieModuleHom.map_top, ← h i, LieSubmodule.map_iSup]
  exact iSup_mono (f i).map_generalizedCharacter_le

/-- A quotient of a Lie module that is the sum of its generalized eigenspaces for the centre is the
sum of its own. -/
theorem iSup_generalizedCharacter_eq_top_of_surjective {f : M →ₗ⁅R,L⁆ N}
    (hf : Function.Surjective f) (h : ⨆ χ, generalizedCharacter R L M χ = ⊤) :
    ⨆ χ, generalizedCharacter R L N χ = ⊤ :=
  iSup_generalizedCharacter_eq_top_of_iSup_range_eq_top (f := fun _ : Unit ↦ f)
    (iSup_const.trans ((LieModuleHom.range_eq_top f).mpr hf)) fun _ ↦ h

/-! ### Exact sequences and ideals of the centre -/

/-- In an exact sequence `M → N → P` of Lie modules, let the ideal `I` of the centre kill `M` and
let `J` kill the image of `n : N` in `P`. Then `I * J` kills `n`. -/
theorem centralAction_apply_eq_zero_of_exact {f : M →ₗ⁅R,L⁆ N} {g : N →ₗ⁅R,L⁆ P}
    (hfg : Function.Exact f g) {I J : Ideal (Subalgebra.center R U)}
    (hM : ∀ z ∈ I, centralAction R L M z = 0) {n : N}
    (hn : ∀ z ∈ J, centralAction R L P z (g n) = 0) {z : Subalgebra.center R U} (hz : z ∈ I * J) :
    centralAction R L N z n = 0 := by
  refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
  · obtain ⟨m, hm⟩ := (hfg _).mp (by rw [map_centralAction, hn b hb])
    rw [map_mul, mul_apply_eq_comp, ← hm, ← map_centralAction, hM a ha, LinearMap.zero_apply,
      map_zero]
  · rw [map_add, LinearMap.add_apply, ha, hb, add_zero]

end CommRing

/-! ### Modules over a field -/

section Field

variable {K : Type u} {L : Type v} {M : Type w} {N : Type x} {P : Type y}
variable [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
  [AddCommGroup P] [Module K P] [LieRingModule L P] [LieModule K L P]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-- **Over a field, a vector is a sum of generalized eigenvectors of the centre exactly when a
finite product of kernels of characters kills it.** Repetitions are allowed in the product. -/
theorem mem_iSup_generalizedCharacter_iff {m : M} :
    m ∈ ⨆ χ, generalizedCharacter K L M χ ↔
      ∃ s : Multiset (Subalgebra.center K U →ₐ[K] K),
        ∀ z ∈ (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
            RingHom.ker (χ : Subalgebra.center K U →+* K)).prod,
          centralAction K L M z m = 0 := by
  -- As a module over the centre, `M` has the generalized eigenspaces as its primary components for
  -- the kernels of the characters.
  let := asModule K L M
  have := isScalarTower_asModule K L M
  have hsmul (z : Subalgebra.center K U) (m : M) : z • m = centralAction K L M z m := by
    rw [Subalgebra.smul_def, asModule_smul_def, centralAction_apply]
  have hM (m : M) : m ∈ ⨆ χ, generalizedCharacter K L M χ ↔
      m ∈ ⨆ χ : Subalgebra.center K U →ₐ[K] K,
        (RingHom.ker (χ : Subalgebra.center K U →+* K)).primaryComponent M := by
    rw [← LieSubmodule.mem_toSubmodule, ← Submodule.mem_toAddSubmonoid,
      ← Submodule.mem_toAddSubmonoid, LieSubmodule.iSup_toSubmodule, Submodule.iSup_toAddSubmonoid,
      Submodule.iSup_toAddSubmonoid]
    exact SetLike.ext_iff.mp (iSup_congr fun χ ↦ AddSubmonoid.ext fun m ↦
      mem_generalizedCharacter_iff_mem_primaryComponent (asModule_ι_smul K L M)) m
  refine (hM m).trans <|
    (Ideal.mem_iSup_primaryComponent_iff fun _ _ ↦ AlgHom.isCoprime_ker).trans ?_
  simp only [Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall, hsmul]

/-- A Lie module killed by a finite product of kernels of characters of the centre is the sum of its
generalized eigenspaces. -/
theorem iSup_generalizedCharacter_eq_top_of_forall_mem_prod
    (s : Multiset (Subalgebra.center K U →ₐ[K] K))
    (h : ∀ z ∈ (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
        RingHom.ker (χ : Subalgebra.center K U →+* K)).prod, centralAction K L M z = 0) :
    ⨆ χ, generalizedCharacter K L M χ = ⊤ :=
  eq_top_iff.mpr fun m _ ↦ mem_iSup_generalizedCharacter_iff.mpr
    ⟨s, fun z hz ↦ by rw [h z hz, LinearMap.zero_apply]⟩

/-- If a finite product of kernels of characters of the centre kills a Lie module, then the
generalized eigenspace of every character outside the product is zero. -/
theorem generalizedCharacter_eq_bot_of_forall_mem_prod
    (s : Multiset (Subalgebra.center K U →ₐ[K] K))
    (h : ∀ z ∈ (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
        RingHom.ker (χ : Subalgebra.center K U →+* K)).prod, centralAction K L M z = 0)
    {χ : Subalgebra.center K U →ₐ[K] K} (hχ : χ ∉ s) : generalizedCharacter K L M χ = ⊥ := by
  -- `ker χ` is coprime to each factor of the product, hence to the product.
  have hcop : IsCoprime (RingHom.ker (χ : Subalgebra.center K U →+* K))
      (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
        RingHom.ker (χ : Subalgebra.center K U →+* K)).prod :=
    Ideal.isCoprime_iff_sup_eq.mpr <| Ideal.sup_multiset_prod_eq_top fun q hq ↦ by
      obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hq
      exact Ideal.isCoprime_iff_sup_eq.mp (AlgHom.isCoprime_ker fun h ↦ hχ (h ▸ hψ))
  refine eq_bot_iff.mpr fun m hm ↦ ?_
  obtain ⟨n, hn⟩ := mem_generalizedCharacter.mp hm
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp (hcop.pow_left (m := n))
  rw [LieSubmodule.mem_bot]
  calc m = centralAction K L M (a + b) m := by rw [hab, map_one, one_apply_eq_self]
    _ = 0 := by rw [map_add, LinearMap.add_apply, hn a ha, h b hb, LinearMap.zero_apply, add_zero]

/-- If a finite product of kernels of characters of the centre kills a Lie module, then only
finitely many characters have a nonzero generalized eigenspace. -/
theorem finite_setOf_generalizedCharacter_ne_bot_of_forall_mem_prod
    (s : Multiset (Subalgebra.center K U →ₐ[K] K))
    (h : ∀ z ∈ (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
        RingHom.ker (χ : Subalgebra.center K U →+* K)).prod, centralAction K L M z = 0) :
    {χ : Subalgebra.center K U →ₐ[K] K | generalizedCharacter K L M χ ≠ ⊥}.Finite :=
  s.finite_toSet.subset fun _ hχ ↦ by_contra fun h' ↦
    hχ (generalizedCharacter_eq_bot_of_forall_mem_prod s h h')

/-- Over a field, a submodule of a Lie module that is the sum of its generalized eigenspaces for the
centre is the sum of its own. -/
theorem iSup_generalizedCharacter_eq_top_of_injective {f : M →ₗ⁅K,L⁆ N}
    (hf : Function.Injective f) (h : ⨆ χ, generalizedCharacter K L N χ = ⊤) :
    ⨆ χ, generalizedCharacter K L M χ = ⊤ := by
  refine eq_top_iff.mpr fun m _ ↦ mem_iSup_generalizedCharacter_iff.mpr ?_
  obtain ⟨s, hs⟩ := mem_iSup_generalizedCharacter_iff.mp (h ▸ LieSubmodule.mem_top (f m))
  exact ⟨s, fun z hz ↦ hf <| by rw [map_centralAction, hs z hz, map_zero]⟩

/-- **Extensions of sums of generalized eigenspaces.** Let `M → N → P` be an exact sequence of Lie
modules. If a finite product of kernels of characters of the centre kills `M`, and `P` is the sum of
its generalized eigenspaces, then `N` is the sum of its own.

It is not enough that `M` is the sum of its generalized eigenspaces. Let an abelian Lie algebra with
basis `x₁, x₂, …` act on the eventually constant sequences in `K`, with `xᵢ` the projection to the
`i`-th coordinate. The finitely supported sequences and the quotient by them are sums of generalized
eigenspaces, but the whole space is not. -/
theorem iSup_generalizedCharacter_eq_top_of_exact {f : M →ₗ⁅K,L⁆ N} {g : N →ₗ⁅K,L⁆ P}
    (hfg : Function.Exact f g) (s : Multiset (Subalgebra.center K U →ₐ[K] K))
    (hM : ∀ z ∈ (s.map fun χ : Subalgebra.center K U →ₐ[K] K ↦
        RingHom.ker (χ : Subalgebra.center K U →+* K)).prod, centralAction K L M z = 0)
    (hP : ⨆ χ, generalizedCharacter K L P χ = ⊤) : ⨆ χ, generalizedCharacter K L N χ = ⊤ := by
  refine eq_top_iff.mpr fun n _ ↦ mem_iSup_generalizedCharacter_iff.mpr ?_
  obtain ⟨t, ht⟩ := mem_iSup_generalizedCharacter_iff.mp (hP ▸ LieSubmodule.mem_top (g n))
  refine ⟨s + t, fun z hz ↦ ?_⟩
  rw [Multiset.map_add, Multiset.prod_add] at hz
  exact centralAction_apply_eq_zero_of_exact hfg hM ht hz

end Field

end TauCeti.UniversalEnvelopingAlgebra
