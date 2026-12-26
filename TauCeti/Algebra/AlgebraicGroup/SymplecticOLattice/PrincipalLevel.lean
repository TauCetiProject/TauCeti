/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SymplecticOLattice.Similitude
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.PrincipalLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant.BlockMatrix
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Principal congruence levels of the similitude group of a symplectic lattice

Let `L` be a symplectic `O`-lattice and `G` its similitude group scheme over `ℤ`, whose points over
a commutative ring `R` are the `O ⊗ R`-linear similitudes of `R ⊗ L`. Write `Ẑ` for the integral
finite adeles of `ℚ`. For an integer `N ≥ 1` this file defines the **principal congruence level**

  `K(N) = ker (G(Ẑ) → G(ℤ/N)) = {g ∈ G(Ẑ) : g ≡ 1 mod N}`

as a subgroup of `G(𝔸_f)`, where `𝔸_f` is the ring of finite adeles of `ℚ`. It is compact and open,
it is normalised by `G(Ẑ)`, and `K(N) ⊆ K(M)` if `M` divides `N`. For `N ≥ 3` it is neat.

The finite adelic points `G(𝔸_f)` are those of the generic fibre `SymplecticOLattice.genericFibre`,
as in `TauCeti.AdelicPoints.FiniteAdelicPoints`. They depend on a basis of the lattice, which is
used to write down the coordinate Hopf algebra; the groups `G(Ẑ)` and `G(ℤ/N)` do not.

## Main declarations

* `TauCeti.SymplecticOLattice.genericFibre`: the coordinate Hopf algebra over `ℚ` of the similitude
  group.
* `TauCeti.SymplecticOLattice.similitudeReduction`: the reduction `G(Ẑ) → G(ℤ/N)`.
* `TauCeti.SymplecticOLattice.integralSimilitudeEmbedding`: the embedding `G(Ẑ) → G(𝔸_f)`.
* `TauCeti.SymplecticOLattice.principalLevel`: the principal level `K(N)`, with
  `TauCeti.SymplecticOLattice.map_ker_similitudeReduction`: it is the image of the kernel of
  reduction.
* `TauCeti.SymplecticOLattice.isOpen_principalLevel`,
  `TauCeti.SymplecticOLattice.isCompact_principalLevel`: it is a compact open subgroup.
* `TauCeti.SymplecticOLattice.isNeatLevel_principalLevel`: it is neat for `N ≥ 3`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.4.1.8 and Remark 1.4.1.9.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.AdelicPoints WithConv
open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V) {n : ℕ} (b : Module.Basis (Fin n) ℤ L.lattice)

/-- **The generic fibre of the similitude group scheme**: the coordinate Hopf algebra over `ℚ`
obtained from `SymplecticOLattice.coordinate` by extension of scalars. -/
abbrev genericFibre : _root_.CommHopfAlgCat.{0} ℚ :=
  CommHopfAlgCat.baseChange (K := ℚ) (L.coordinate b)

/-! ### Reduction modulo `N` -/

section Reduction

variable (N : ℕ) [NeZero N]

/-- **Reduction modulo `N`** of the similitudes over the integral finite adeles, the homomorphism
`G(Ẑ) → G(ℤ/N)`. -/
def similitudeReduction : L.similitudePoints (integralAdeles ℤ ℚ) →* L.similitudePoints (ZMod N) :=
  L.similitudeMap (integralAdelesToZMod N)

/-- Unfolding lemma for `TauCeti.SymplecticOLattice.similitudeReduction`. -/
theorem similitudeReduction_def :
    L.similitudeReduction N = L.similitudeMap (integralAdelesToZMod N) :=
  (rfl)

/-- The multiplier of the reduction modulo `N` is the reduction of the multiplier. -/
theorem similitudeMultiplier_similitudeReduction (p : L.similitudePoints (integralAdeles ℤ ℚ)) :
    L.similitudeMultiplier (ZMod N) (L.similitudeReduction N p) =
      Units.map (integralAdelesToZMod N : integralAdeles ℤ ℚ →* ZMod N)
        (L.similitudeMultiplier (integralAdeles ℤ ℚ) p) :=
  L.similitudeMultiplier_similitudeMap _ p

end Reduction

/-! ### Integral points in the finite adelic points -/

/-- The points of a Hopf algebra over `ℤ` do not depend on the structure of `ℤ`-algebra on the value
ring `S`, which is unique. The ring `Ẑ` has such a structure as a ring and another one as a
subalgebra of the finite adeles, and they do not agree by unfolding definitions. -/
private def intPointsCongr {H S : Type*} [CommRing H] [HopfAlgebra ℤ H] [CommRing S]
    (i₁ i₂ : Algebra ℤ S) :
    (letI := i₁; WithConv (H →ₐ[ℤ] S)) ≃* (letI := i₂; WithConv (H →ₐ[ℤ] S)) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  exact MulEquiv.refl _

private theorem intPointsCongr_apply {H S : Type*} [CommRing H] [HopfAlgebra ℤ H] [CommRing S]
    (i₁ i₂ : Algebra ℤ S) (f : letI := i₁; WithConv (H →ₐ[ℤ] S)) (h : H) :
    (letI := i₂; (intPointsCongr i₁ i₂ f).ofConv h) = (letI := i₁; f.ofConv h) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

/-- A point `f` with values in `S` maps to the identity under a ring homomorphism `φ` out of `S`
exactly when `φ` kills the differences `f(h) - ε(h)`. -/
private theorem mapValue_toIntAlgHom_eq_one_iff {H S T : Type*} [CommRing H] [HopfAlgebra ℤ H]
    [CommRing S] [CommRing T] (φ : S →+* T) (f : WithConv (H →ₐ[ℤ] S)) :
    AlgHom.mapValue φ.toIntAlgHom f = 1 ↔
      ∀ h, f.ofConv h - ((Bialgebra.counitAlgHom ℤ H h : ℤ) : S) ∈ RingHom.ker φ := by
  rw [← MonoidHom.mem_ker, HopfAlgebra.ker_mapValue_eq_congruenceSubgroup,
    HopfAlgebra.mem_congruenceSubgroup_iff]
  exact forall_congr' fun h ↦ by rw [eq_intCast]; rfl

/-- The points of the coordinate Hopf algebra of the similitude group over `Ẑ`, as a subalgebra of
the finite adeles, are the similitudes over `Ẑ`. -/
private def integralPointsEquiv :
    L.similitudePoints (integralAdeles ℤ ℚ) ≃*
      WithConv (L.coordinate b →ₐ[ℤ] integralAdeles ℤ ℚ) :=
  (L.coordinatePoints b (integralAdeles ℤ ℚ)).symm.trans (intPointsCongr _ _)

private theorem integralPointsEquiv_apply (p : L.similitudePoints (integralAdeles ℤ ℚ))
    (h : L.coordinate b) : (L.integralPointsEquiv b p).ofConv h =
      ((L.coordinatePoints b (integralAdeles ℤ ℚ)).symm p).ofConv h :=
  intPointsCongr_apply _ _ _ h

/-- **The embedding `G(Ẑ) → G(𝔸_f)`** of the similitudes over the integral finite adeles in the
finite adelic points of the similitude group. -/
def integralSimilitudeEmbedding :
    L.similitudePoints (integralAdeles ℤ ℚ) →* FiniteAdelicPoints ℤ ℚ (L.genericFibre b) :=
  (IntegralModel.pointsMap (O := ℤ) (A := L.coordinate b) (BialgEquiv.refl ℚ (L.genericFibre b))
    (integralAdeles ℤ ℚ)).comp (L.integralPointsEquiv b).toMonoidHom

/-- The point of `G(𝔸_f)` attached to a similitude `p` over `Ẑ`, restricted to the coordinate ring
over `ℤ`, has the values of the point of `G(Ẑ)` attached to `p`. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side to a value at `1 ⊗ₜ h`.
theorem baseChangePointsMulEquiv_symm_integralSimilitudeEmbedding
    (p : L.similitudePoints (integralAdeles ℤ ℚ)) (h : L.coordinate b) :
    ((AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := ℚ) (A := L.coordinate b)).symm
        (L.integralSimilitudeEmbedding b p)).ofConv h =
      (((L.coordinatePoints b (integralAdeles ℤ ℚ)).symm p).ofConv h : integralAdeles ℤ ℚ) := by
  rw [← integralPointsEquiv_apply]
  exact IntegralModel.pointsMap_apply_one_tmul (O := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFibre b)) (integralAdeles ℤ ℚ) (L.integralPointsEquiv b p) h

/-- The map `G(Ẑ) → G(𝔸_f)` is injective. -/
theorem integralSimilitudeEmbedding_injective :
    Function.Injective (L.integralSimilitudeEmbedding b) :=
  (IntegralModel.pointsMap_injective (O := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFibre b)) (integralAdeles ℤ ℚ)).comp
    (L.integralPointsEquiv b).injective

/-! ### The principal levels -/

/-- **The principal congruence level** `K(N) = {g ∈ G(Ẑ) : g ≡ 1 mod N}` of the similitude group of
a symplectic `O`-lattice, a subgroup of `G(𝔸_f)`. -/
def principalLevel (N : ℕ) : Subgroup (FiniteAdelicPoints ℤ ℚ (L.genericFibre b)) :=
  IntegralModel.principalLevel (R := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFibre b)) (Ideal.span {(N : ℤ)})

/-- The principal level is that of the integral model of the similitude group given by the
lattice. -/
theorem principalLevel_def (N : ℕ) : L.principalLevel b N =
    IntegralModel.principalLevel (R := ℤ) (A := L.coordinate b)
      (BialgEquiv.refl ℚ (L.genericFibre b)) (Ideal.span {(N : ℤ)}) :=
  (rfl)

/-- **An integral similitude lies in `K(N)` exactly when it reduces to `1` modulo `N`.** -/
@[simp]
theorem integralSimilitudeEmbedding_mem_principalLevel_iff {N : ℕ} [NeZero N]
    {p : L.similitudePoints (integralAdeles ℤ ℚ)} :
    L.integralSimilitudeEmbedding b p ∈ L.principalLevel b N ↔ L.similitudeReduction N p = 1 := by
  obtain ⟨f, rfl⟩ := (L.coordinatePoints b (integralAdeles ℤ ℚ)).surjective p
  rw [similitudeReduction_def, ← coordinatePoints_mapValue, map_eq_one_iff _ (MulEquiv.injective _)]
  refine (IntegralModel.pointsMap_mem_principalLevel_iff (R := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFibre b))).trans <| HopfAlgebra.mem_congruenceSubgroup_iff.trans <|
      .trans (forall_congr' fun h ↦ ?_)
        (mapValue_toIntAlgHom_eq_one_iff (integralAdelesToZMod N) f).symm
  have hf := L.integralPointsEquiv_apply b (L.coordinatePoints b (integralAdeles ℤ ℚ) f) h
  rw [MulEquiv.symm_apply_apply] at hf
  rw [← ker_integralAdelesToZMod, eq_intCast, ← hf]
  rfl

/-- **The principal level is the kernel of reduction**: `K(N)` is the image in `G(𝔸_f)` of the
kernel of `G(Ẑ) → G(ℤ/N)`. -/
theorem map_ker_similitudeReduction (N : ℕ) [NeZero N] :
    (L.similitudeReduction N).ker.map (L.integralSimilitudeEmbedding b) =
      L.principalLevel b N := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (L.integralSimilitudeEmbedding_mem_principalLevel_iff b).mpr hp
  · obtain ⟨x, hx⟩ := IntegralModel.principalLevel_le_range _ _ hg
    have hp : L.integralSimilitudeEmbedding b ((L.integralPointsEquiv b).symm x) = g := by
      rw [← hx, integralSimilitudeEmbedding, MonoidHom.comp_apply]
      exact congrArg _ ((L.integralPointsEquiv b).apply_symm_apply x)
    refine ⟨_, ?_, hp⟩
    rwa [SetLike.mem_coe, MonoidHom.mem_ker,
      ← L.integralSimilitudeEmbedding_mem_principalLevel_iff b, hp]

/-- `K(1) = G(Ẑ)`. -/
@[simp]
theorem principalLevel_one :
    L.principalLevel b 1 = (L.integralSimilitudeEmbedding b).range := by
  rw [principalLevel_def, Nat.cast_one, Ideal.span_singleton_one, IntegralModel.principalLevel_top,
    integralSimilitudeEmbedding, MonoidHom.range_comp, MonoidHom.range_eq_map]
  exact congrArg _ (MonoidHom.range_eq_top.mpr (L.integralPointsEquiv b).surjective).symm

/-- If `M` divides `N`, then `K(N) ⊆ K(M)`. -/
theorem principalLevel_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    L.principalLevel b N ≤ L.principalLevel b M :=
  IntegralModel.principalLevel_mono _ <| Ideal.span_singleton_le_span_singleton.mpr <|
    Int.natCast_dvd_natCast.mpr h

/-- The principal levels are normalised by `G(Ẑ)`. -/
theorem conj_mem_principalLevel {N : ℕ} {g : FiniteAdelicPoints ℤ ℚ (L.genericFibre b)}
    (hg : g ∈ L.principalLevel b N) (p : L.similitudePoints (integralAdeles ℤ ℚ)) :
    L.integralSimilitudeEmbedding b p * g * (L.integralSimilitudeEmbedding b p)⁻¹ ∈
      L.principalLevel b N :=
  IntegralModel.conj_mem_principalLevel _ hg (L.integralPointsEquiv b p)

/-- **The principal levels are open** in `G(𝔸_f)`. -/
theorem isOpen_principalLevel (N : ℕ) [NeZero N] :
    IsOpen (L.principalLevel b N : Set (FiniteAdelicPoints ℤ ℚ (L.genericFibre b))) :=
  IntegralModel.isOpen_principalLevel _ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))

/-- **The principal levels are compact.** -/
theorem isCompact_principalLevel (N : ℕ) [NeZero N] :
    IsCompact (L.principalLevel b N : Set (FiniteAdelicPoints ℤ ℚ (L.genericFibre b))) := by
  have (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact IntegralModel.isCompact_principalLevel _ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))

/-- **The principal level `K(N)` is neat for `N ≥ 3`**, over every field of characteristic zero. -/
theorem isNeatLevel_principalLevel (F : Type*) [Field F] [Algebra ℚ F] {N : ℕ} (hN : 3 ≤ N) :
    IsNeatLevel F (L.principalLevel b N) := by
  obtain ⟨p, m, hp, hm, hdvd⟩ := Nat.exists_prime_pow_dvd_of_three_le hN
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp'.ne_zero).mpr hp',
      Ideal.span_singleton_natCast_ne_bot hp.ne_zero⟩
  exact IntegralModel.isNeatLevel_principalLevel _ F
    (EquivariantSimilitude.comul_blockMatrix ℤ n (L.gramMatrix b) (L.actionMatrices b))
    (EquivariantSimilitude.counit_blockMatrix ℤ n _ _)
    (EquivariantSimilitude.adjoin_blockMatrix ℤ n _ _) (v := v) hp
    (Ideal.mem_span_singleton_self _) (Nat.cast_ne_zero.mpr hp.ne_zero) hm
    (Ideal.span_singleton_le_span_singleton.mpr (Int.natCast_dvd_natCast.mpr hdvd))

end TauCeti.SymplecticOLattice
