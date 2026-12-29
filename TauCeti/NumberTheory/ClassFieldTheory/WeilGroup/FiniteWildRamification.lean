/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.FiniteWildRamification
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Discretization
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Langlands parameters have finite wild ramification

Let `K` be a nonarchimedean local field of residue characteristic `p`, with Weil group `W_K` and
wild inertia `P_K`. Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical and with
`p ∈ Rˣ`, for example `R = ℤ_ℓ` with `ℓ ≠ p`. Let `H` be a Hopf algebra of finite type over a
commutative ring `k`, let `A` be a commutative algebra over `k` and over `R`, let a group `Q` act on
the `A`-points of `H`, and let `η : W_K → Q` have open kernel. The basic case is `k = R`; another is
`k = ℚ_ℓ` with `R = ℤ_ℓ`. A Langlands parameter with values in the `A`-points of `H` is a crossed
cocycle `c` of `W_K`, for the action through `η`, that is continuous in the sense of Fargues and
Scholze. For finite wild ramification we use only the continuity on `P_K`: the function `x ↦ c x h`
on `P_K` is FG-continuous over `R` for each `h ∈ H`. The last result below uses the continuity on
the whole inertia group.

The group `P_K` is a compact pro-`p` group, so its pro-order is invertible in `R`. Hence the wild
cutoff of `c`, the subgroup of `P_K` where `c` and `η` are trivial, is open in `P_K`. It is normal
in `W_K`, and `c` is inflated from a crossed cocycle of the quotient of `W_K` by it
(`TauCeti.CrossedCocycle.descend`). In particular, `c` takes finitely many values on `P_K`.

Here `P_K` is the subgroup `(wildInertiaSubgroup K).comap (weilToAbsolute K)` of `W_K`.

## Main results

The following are in the namespace `TauCeti.ClassFieldTheory`.

* `isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous`: the
  wild cutoff of a crossed cocycle is open in `P_K` exactly when the cocycle is continuous on `P_K`.
  The case `R = ℤ_ℓ`, with `ℓ` different from the residue characteristic, is
  `isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous_padicInt`.
* `finite_image_comap_wildInertiaSubgroup_of_forall_fgContinuous`: a crossed cocycle that is
  continuous on `P_K` has finite image on `P_K`.
* `exists_openSubgroup_inertia_forall_apply_eq_one_of_inertiaPadicTameCharacter_eq_one`:
  let `ℓ` be a prime different from the residue characteristic, and let `A` be a `ℤ_ℓ`-algebra. A
  crossed cocycle that is continuous on the inertia group over `ℤ_ℓ` is trivial on `J ∩ ker t_ℓ` for
  an open subgroup `J` of inertia and the `ℓ`-adic tame character `t_ℓ`.

The last result assumes continuity over `ℤ_ℓ` on the whole inertia group, and it gives more than
finite wild ramification: `c` is trivial on an open subgroup of `ker t_ℓ`. This kernel contains wild
inertia and the prime-to-`ℓ` part of tame inertia, and it also has pro-order prime to `ℓ`
(`TauCeti.hasUnitProOrder_ker_inertiaPadicTameCharacter`).

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1,
  Remark VIII.1.2 and the proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
-/

public section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The pro-order of wild inertia, as a topological subgroup of the Weil group, is invertible in a
semiring in which the residue characteristic is invertible. -/
theorem hasUnitProOrder_comap_wildInertiaSubgroup {R : Type*} [Semiring R]
    (hp : IsUnit (ringChar 𝓀[K] : R)) :
    HasUnitProOrder R ((wildInertiaSubgroup K).comap (weilToAbsolute K)) := by
  have := isCompact_iff_compactSpace.1 (isCompact_comap_wildInertiaSubgroup K)
  exact (isProP_comap_wildInertiaSubgroup K (ringChar 𝓀[K])).hasUnitProOrder hp

section General

variable {R k Q H A : Type*} [CommRing R] [TopologicalSpace R] [IsNoetherianRing R] [Group Q]
  [CommRing k] [Ring H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A] [Algebra k A]
  [Algebra R A] {I : Ideal R} {β : Q →* MulAut (WithConv (H →ₐ[k] A))} {η : WeilGroup K →* Q}
  {c : CrossedCocycle (β.comp η)}

/-- **Langlands parameters have finite wild ramification.** Let the residue characteristic of `K` be
invertible in the noetherian `I`-adic ring `R` with `I` in the Jacobson radical, and let `A` be a
commutative algebra over `R` and over a commutative ring `k`. For a crossed cocycle `c` of `W_K`
with values in the `A`-points of a Hopf algebra `H` of finite type over `k`, for an action through a
homomorphism `η` with open kernel, the wild cutoff is open in wild inertia exactly when `x ↦ c x h`
is FG-continuous over `R` on wild inertia for each `h : H`. -/
theorem isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous
    (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) (hp : IsUnit (ringChar 𝓀[K] : R))
    (hη : IsOpen (η.ker : Set (WeilGroup K))) :
    IsOpen ((c.wildCutoff ((wildInertiaSubgroup K).comap (weilToAbsolute K))).subgroupOf
        ((wildInertiaSubgroup K).comap (weilToAbsolute K)) :
          Set ((wildInertiaSubgroup K).comap (weilToAbsolute K))) ↔
      ∀ h, FGContinuous R fun x : (wildInertiaSubgroup K).comap (weilToAbsolute K) ↦
        (c x).ofConv h :=
  CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff_forall_fgContinuous hI hIj
    (isCompact_comap_wildInertiaSubgroup K) (hasUnitProOrder_comap_wildInertiaSubgroup K hp)
    (by simpa [Subgroup.coe_subgroupOf] using hη.preimage continuous_subtypeVal)

/-- Let the residue characteristic of `K` be invertible in the noetherian `I`-adic ring `R` with `I`
in the Jacobson radical, and let `A` be a commutative algebra over `R` and over a commutative ring
`k`. Let `c` be a crossed cocycle of `W_K` with values in the `A`-points of a Hopf algebra `H` of
finite type over `k`, for an action through a homomorphism `η` with open kernel. If `x ↦ c x h` is
FG-continuous over `R` on wild inertia for each `h : H`, then `c` takes finitely many values on wild
inertia. -/
theorem finite_image_comap_wildInertiaSubgroup_of_forall_fgContinuous (hI : IsAdic I)
    (hIj : I ≤ Ring.jacobson R) (hp : IsUnit (ringChar 𝓀[K] : R))
    (hη : IsOpen (η.ker : Set (WeilGroup K)))
    (hc : ∀ h, FGContinuous R fun x : (wildInertiaSubgroup K).comap (weilToAbsolute K) ↦
      (c x).ofConv h) :
    (c '' ((wildInertiaSubgroup K).comap (weilToAbsolute K))).Finite :=
  CrossedCocycle.finite_image_of_isOpen_wildCutoff_subgroupOf
    (isCompact_comap_wildInertiaSubgroup K)
    ((isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous
      hI hIj hp hη).2 hc)

end General

/-- **Finite wild ramification over `ℤ_ℓ`.** Let `ℓ` be a prime different from the residue
characteristic of `K`, and let `A` be a commutative algebra over `ℤ_ℓ` and over a commutative ring
`k`. For a crossed cocycle `c` of `W_K` with values in the `A`-points of a Hopf algebra `H` of
finite type over `k`, for an action through a homomorphism `η` with open kernel, the wild cutoff is
open in wild inertia exactly when `x ↦ c x h` is FG-continuous over `ℤ_ℓ` on wild inertia for each
`h : H`. -/
theorem isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous_padicInt
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {k Q H A : Type*} [CommRing k]
    [Group Q] [Ring H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A] [Algebra k A]
    [Algebra ℤ_[ℓ] A] {β : Q →* MulAut (WithConv (H →ₐ[k] A))} {η : WeilGroup K →* Q}
    {c : CrossedCocycle (β.comp η)} (hη : IsOpen (η.ker : Set (WeilGroup K))) :
    IsOpen ((c.wildCutoff ((wildInertiaSubgroup K).comap (weilToAbsolute K))).subgroupOf
        ((wildInertiaSubgroup K).comap (weilToAbsolute K)) :
          Set ((wildInertiaSubgroup K).comap (weilToAbsolute K))) ↔
      ∀ h, FGContinuous ℤ_[ℓ] fun x : (wildInertiaSubgroup K).comap (weilToAbsolute K) ↦
        (c x).ofConv h :=
  isOpen_wildCutoff_comap_wildInertiaSubgroup_subgroupOf_iff_forall_fgContinuous
    (IsLocalRing.isAdic_maximalIdeal ℤ_[ℓ]) (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
    (PadicInt.isUnit_natCast_of_coprime hℓ) hη

/-- **An `ℓ`-adic crossed cocycle factors through the `ℓ`-adic tame character near `1`.** Let `ℓ` be
a prime different from the residue characteristic of `K`. Let `c` be a crossed cocycle of `W_K` with
values in the `A`-points of a Hopf algebra `H` of finite type over a commutative ring `k`, for an
action through a homomorphism `η` with open kernel. Let `A` also be a `ℤ_ℓ`-algebra,
and let `σ ↦ c σ h` be FG-continuous over `ℤ_ℓ` on inertia for each `h : H`. Then there is an open
subgroup `J` of inertia on which `η` is trivial, such that `c` is trivial on the intersection of `J`
with the kernel of the `ℓ`-adic tame character. -/
theorem exists_openSubgroup_inertia_forall_apply_eq_one_of_inertiaPadicTameCharacter_eq_one
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {k H A Q : Type*} [CommRing k]
    [Ring H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A] [Algebra k A]
    [Algebra ℤ_[ℓ] A] [Group Q] {β : Q →* MulAut (WithConv (H →ₐ[k] A))} {η : WeilGroup K →* Q}
    {c : CrossedCocycle (β.comp η)} (hη : IsOpen (η.ker : Set (WeilGroup K)))
    (hc : ∀ h, FGContinuous ℤ_[ℓ] fun σ : inertiaSubgroup K ↦ (c (inertiaToWeil K σ)).ofConv h) :
    ∃ J : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ J, η (inertiaToWeil K σ) = 1 ∧
      (inertiaPadicTameCharacter K hℓ σ = 1 → c (inertiaToWeil K σ) = 1) := by
  set D := (inertiaPadicTameCharacter K hℓ).ker
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : CompactSpace D := isCompact_iff_compactSpace.1
    (inertiaPadicTameCharacter K hℓ).isClosed_ker.isCompact
  -- The restriction of `c` to inertia, a crossed cocycle for the restriction of `η`.
  let c' : CrossedCocycle (β.comp (η.comp (inertiaToWeil K))) := c.comap (inertiaToWeil K)
  have hc' (σ) : c' σ = c (inertiaToWeil K σ) := c.comap_apply (inertiaToWeil K) σ
  have ho : IsOpen ((η.comp (inertiaToWeil K)).ker : Set (inertiaSubgroup K)) := by
    rw [← MonoidHom.comap_ker]
    exact hη.preimage (isOpenEmbedding_inertiaToWeil K).continuous
  have hD := D.subgroupOf_isOpen _ ho
  -- The kernel `D` of the tame character has pro-order prime to `ℓ`, so the cutoff is open in it.
  have hW := CrossedCocycle.isOpen_wildCutoff_subgroupOf_of_forall_fgContinuous (c := c') (P := D)
    (IsLocalRing.isAdic_maximalIdeal ℤ_[ℓ]) (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
    hD ((hasUnitProOrder_ker_inertiaPadicTameCharacter K hℓ).of_isOpen hD)
    fun h ↦ by simpa only [hc'] using (hc h).comp continuous_subtypeVal
  obtain ⟨N, hN⟩ := D.exists_openNormalSubgroup_comap_le ⟨_, hW⟩
  refine ⟨N.toOpenSubgroup ⊓ ⟨_, ho⟩, fun σ hσ ↦ ?_⟩
  obtain ⟨hσN, hσU⟩ := OpenSubgroup.mem_inf.1 hσ
  refine ⟨MonoidHom.mem_ker.1 hσU, fun ht ↦ ?_⟩
  have hσW : (⟨σ, MonoidHom.mem_ker.2 ht⟩ : D) ∈ (c'.wildCutoff D).subgroupOf D :=
    hN (Subgroup.mem_comap.2 hσN)
  exact (hc' σ).symm.trans
    (CrossedCocycle.apply_eq_one_of_mem_wildCutoff (Subgroup.mem_subgroupOf.1 hσW))

end TauCeti.ClassFieldTheory
