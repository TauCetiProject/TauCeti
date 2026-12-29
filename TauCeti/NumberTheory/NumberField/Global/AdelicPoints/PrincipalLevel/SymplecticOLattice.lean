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
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant.BlockMatrix
import TauCeti.Algebra.AlgebraicGroup.Hopf.IntPoints
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Principal congruence levels of the similitude group of a symplectic lattice

Let `L` be a symplectic `O`-lattice and `G` its similitude group scheme over `ℤ`, whose points over
a commutative ring `R` are the `O ⊗ R`-linear similitudes of `R ⊗ L`. Write `Ô` for the integral
finite adeles of `ℚ`. For an integer `N ≥ 1` this file defines the **principal congruence level**

  `K(N) = ker (G(Ô) → G(ℤ/N)) = {g ∈ G(Ô) : g ≡ 1 mod N}`

as a subgroup of `G(𝔸_f)`, where `𝔸_f` is the ring of finite adeles of `ℚ`. It is compact and open,
it is normalised by `G(Ô)`, and `K(N) ⊆ K(M)` if `M` divides `N`. For `N ≥ 3` it is neat.

The finite adelic points `G(𝔸_f)` are those of the generic fibre `SymplecticOLattice.genericFiber`,
as in `TauCeti.AdelicPoints.FiniteAdelicPoints`. They are written with a basis of the lattice, which
is used to write down the coordinate Hopf algebra; the groups `G(Ô)` and `G(ℤ/N)` are not. The
groups `G(𝔸_f)` of two bases are canonically isomorphic, compatibly with the embeddings of `G(Ô)`
and with the principal levels.

## Main declarations

* `TauCeti.SymplecticOLattice.genericFiber`: the coordinate Hopf algebra over `ℚ` of the similitude
  group. Its finite adelic points are determined by their values on the coordinate ring over `ℤ`
  (`TauCeti.SymplecticOLattice.finiteAdelicPoints_ext`).
* `TauCeti.SymplecticOLattice.similitudeReduction`: the reduction `G(Ô) → G(ℤ/N)`.
* `TauCeti.SymplecticOLattice.integralSimilitudeEmbedding`: the embedding `G(Ô) → G(𝔸_f)`.
* `TauCeti.SymplecticOLattice.principalLevel`: the principal level `K(N)`, with
  `TauCeti.SymplecticOLattice.map_ker_similitudeReduction`: it is the image of the kernel of
  reduction.
* `TauCeti.SymplecticOLattice.isOpen_principalLevel`,
  `TauCeti.SymplecticOLattice.isCompact_principalLevel`: it is a compact open subgroup.
* `TauCeti.SymplecticOLattice.isNeatLevel_principalLevel`: it is neat for `N ≥ 3`.
* `TauCeti.SymplecticOLattice.finiteAdelicPointsCongr`: the change of basis on `G(𝔸_f)`, with
  `TauCeti.SymplecticOLattice.map_finiteAdelicPointsCongr_principalLevel`: it carries `K(N)` to
  `K(N)`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.4.1.8 and Remark 1.4.1.9.
-/

public section

noncomputable section

open CategoryTheory (Iso)
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.AdelicPoints WithConv
open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V) {n : ℕ} (b : Module.Basis (Fin n) ℤ L.lattice)

/-- **The generic fibre of the similitude group scheme**: the coordinate Hopf algebra over `ℚ`
obtained from `SymplecticOLattice.coordinate` by extension of scalars. -/
abbrev genericFiber : _root_.CommHopfAlgCat.{0} ℚ :=
  CommHopfAlgCat.baseChange (K := ℚ) (L.coordinate b)

-- `1 ⊗ₜ a` lies in a tensor product over the `ℤ`-module structure that `L.coordinate b` has as a
-- `ℤ`-algebra, not over the one it has as an additive group.
attribute [-instance] AddCommGroup.toIntModule in
/-- A finite adelic point of the similitude group is determined by its values on the coordinate ring
over `ℤ`. -/
theorem finiteAdelicPoints_ext {g g' : FiniteAdelicPoints ℤ ℚ (L.genericFiber b)}
    (h : ∀ a : L.coordinate b, g.ofConv (1 ⊗ₜ[ℤ] a) = g'.ofConv (1 ⊗ₜ[ℤ] a)) : g = g' :=
  IntegralModel.points_ext (O := ℤ) (A := L.coordinate b) (BialgEquiv.refl ℚ (L.genericFiber b)) h

/-! ### Reduction modulo `N` -/

section Reduction

variable (N : ℕ) [NeZero N]

/-- **Reduction modulo `N`** of the similitudes over the integral finite adeles, the homomorphism
`G(Ô) → G(ℤ/N)`. -/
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

/-- The points of the coordinate Hopf algebra of the similitude group over `Ô`, as a subalgebra of
the finite adeles, are the similitudes over `Ô`. -/
private def integralPointsEquiv :
    L.similitudePoints (integralAdeles ℤ ℚ) ≃*
      WithConv (L.coordinate b →ₐ[ℤ] integralAdeles ℤ ℚ) :=
  (L.coordinatePoints b (integralAdeles ℤ ℚ)).symm.trans (AlgHom.intPointsCongr _ _)

private theorem integralPointsEquiv_apply (p : L.similitudePoints (integralAdeles ℤ ℚ))
    (h : L.coordinate b) : (L.integralPointsEquiv b p).ofConv h =
      ((L.coordinatePoints b (integralAdeles ℤ ℚ)).symm p).ofConv h :=
  AlgHom.intPointsCongr_apply _ _ _ h

/-- **The embedding `G(Ô) → G(𝔸_f)`** of the similitudes over the integral finite adeles in the
finite adelic points of the similitude group. -/
def integralSimilitudeEmbedding :
    L.similitudePoints (integralAdeles ℤ ℚ) →* FiniteAdelicPoints ℤ ℚ (L.genericFiber b) :=
  (IntegralModel.pointsMap (O := ℤ) (A := L.coordinate b) (BialgEquiv.refl ℚ (L.genericFiber b))
    (integralAdeles ℤ ℚ)).comp (L.integralPointsEquiv b).toMonoidHom

/-- The embedding is `IntegralModel.pointsMap` on the point of the coordinate Hopf algebra attached
to a similitude. -/
private theorem integralSimilitudeEmbedding_apply (p : L.similitudePoints (integralAdeles ℤ ℚ)) :
    L.integralSimilitudeEmbedding b p = IntegralModel.pointsMap (O := ℤ) (A := L.coordinate b)
      (BialgEquiv.refl ℚ (L.genericFiber b)) (integralAdeles ℤ ℚ) (L.integralPointsEquiv b p) :=
  rfl

-- See the comment on `finiteAdelicPoints_ext`.
attribute [-instance] AddCommGroup.toIntModule in
/-- The point of `G(𝔸_f)` attached to a similitude `p` over `Ô` has, on the coordinate ring over
`ℤ`, the values of the point of `G(Ô)` attached to `p`. -/
@[simp]
theorem integralSimilitudeEmbedding_apply_one_tmul
    (p : L.similitudePoints (integralAdeles ℤ ℚ)) (h : L.coordinate b) :
    (L.integralSimilitudeEmbedding b p).ofConv (1 ⊗ₜ[ℤ] h) =
      (((L.coordinatePoints b (integralAdeles ℤ ℚ)).symm p).ofConv h : integralAdeles ℤ ℚ) := by
  rw [← integralPointsEquiv_apply, integralSimilitudeEmbedding_apply]
  exact IntegralModel.pointsMap_apply_one_tmul (O := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFiber b)) (integralAdeles ℤ ℚ) (L.integralPointsEquiv b p) h

/-- The map `G(Ô) → G(𝔸_f)` is injective. -/
theorem integralSimilitudeEmbedding_injective :
    Function.Injective (L.integralSimilitudeEmbedding b) :=
  fun p q h ↦ by
    rw [integralSimilitudeEmbedding_apply, integralSimilitudeEmbedding_apply] at h
    exact (L.integralPointsEquiv b).injective (IntegralModel.pointsMap_injective _ _ h)

/-! ### The principal levels -/

/-- **The principal congruence level** `K(N) = {g ∈ G(Ô) : g ≡ 1 mod N}` of the similitude group of
a symplectic `O`-lattice, a subgroup of `G(𝔸_f)`. -/
def principalLevel (N : ℕ) : Subgroup (FiniteAdelicPoints ℤ ℚ (L.genericFiber b)) :=
  IntegralModel.principalLevel (R := ℤ) (A := L.coordinate b)
    (BialgEquiv.refl ℚ (L.genericFiber b)) (Ideal.span {(N : ℤ)})

/-- The principal level is that of the integral model of the similitude group given by the
lattice. -/
theorem principalLevel_def (N : ℕ) : L.principalLevel b N =
    IntegralModel.principalLevel (R := ℤ) (A := L.coordinate b)
      (BialgEquiv.refl ℚ (L.genericFiber b)) (Ideal.span {(N : ℤ)}) :=
  (rfl)

/-- **An integral similitude lies in `K(N)` exactly when it reduces to `1` modulo `N`.** -/
@[simp]
theorem integralSimilitudeEmbedding_mem_principalLevel_iff {N : ℕ} [NeZero N]
    {p : L.similitudePoints (integralAdeles ℤ ℚ)} :
    L.integralSimilitudeEmbedding b p ∈ L.principalLevel b N ↔ L.similitudeReduction N p = 1 := by
  obtain ⟨f, rfl⟩ := (L.coordinatePoints b (integralAdeles ℤ ℚ)).surjective p
  rw [integralSimilitudeEmbedding_apply, principalLevel_def,
    IntegralModel.pointsMap_mem_principalLevel_iff, HopfAlgebra.mem_congruenceSubgroup_iff,
    similitudeReduction_def, ← coordinatePoints_mapValue, map_eq_one_iff _ (MulEquiv.injective _)]
  -- The point `f` is over `Ô` with its structure of `ℤ`-algebra as a ring.
  have hf := letI : Algebra ℤ (integralAdeles ℤ ℚ) := Ring.toIntAlgebra _
    HopfAlgebra.mapValue_eq_one_iff (H := L.coordinate b) (integralAdelesToZMod N).toIntAlgHom
      (x := f)
  refine .trans (forall_congr' fun h ↦ ?_) hf.symm
  rw [integralPointsEquiv_apply, MulEquiv.symm_apply_apply, RingHom.toIntAlgHom_toRingHom,
    ker_integralAdelesToZMod, eq_intCast, eq_intCast]

/-- **The principal level is the kernel of reduction**: `K(N)` is the image in `G(𝔸_f)` of the
kernel of `G(Ô) → G(ℤ/N)`. -/
theorem map_ker_similitudeReduction (N : ℕ) [NeZero N] :
    (L.similitudeReduction N).ker.map (L.integralSimilitudeEmbedding b) =
      L.principalLevel b N := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (L.integralSimilitudeEmbedding_mem_principalLevel_iff b).mpr hp
  · obtain ⟨x, hx⟩ := IntegralModel.principalLevel_le_range _ _ hg
    have hp : L.integralSimilitudeEmbedding b ((L.integralPointsEquiv b).symm x) = g := by
      rw [← hx, integralSimilitudeEmbedding_apply, MulEquiv.apply_symm_apply]
    refine ⟨_, ?_, hp⟩
    rwa [SetLike.mem_coe, MonoidHom.mem_ker,
      ← L.integralSimilitudeEmbedding_mem_principalLevel_iff b, hp]

/-- `K(1) = G(Ô)`. -/
@[simp]
theorem principalLevel_one :
    L.principalLevel b 1 = (L.integralSimilitudeEmbedding b).range := by
  rw [principalLevel_def, Nat.cast_one, Ideal.span_singleton_one, IntegralModel.principalLevel_top,
    integralSimilitudeEmbedding, MonoidHom.range_comp, MonoidHom.range_eq_map]
  exact congrArg _ (MonoidHom.range_eq_top.mpr (L.integralPointsEquiv b).surjective).symm

/-- `K(0)` is trivial. -/
@[simp]
theorem principalLevel_zero : L.principalLevel b 0 = ⊥ := by
  rw [principalLevel_def, Nat.cast_zero, Ideal.span_singleton_eq_bot.mpr rfl,
    IntegralModel.principalLevel_bot]

/-- If `M` divides `N`, then `K(N) ⊆ K(M)`. -/
theorem principalLevel_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    L.principalLevel b N ≤ L.principalLevel b M :=
  IntegralModel.principalLevel_mono _ <| Ideal.span_singleton_le_span_singleton.mpr <|
    Int.natCast_dvd_natCast.mpr h

/-- The principal levels are normalised by `G(Ô)`. -/
theorem conj_mem_principalLevel {N : ℕ} {g : FiniteAdelicPoints ℤ ℚ (L.genericFiber b)}
    (hg : g ∈ L.principalLevel b N) (p : L.similitudePoints (integralAdeles ℤ ℚ)) :
    L.integralSimilitudeEmbedding b p * g * (L.integralSimilitudeEmbedding b p)⁻¹ ∈
      L.principalLevel b N := by
  rw [principalLevel_def] at hg ⊢
  rw [integralSimilitudeEmbedding_apply]
  exact IntegralModel.conj_mem_principalLevel _ hg (L.integralPointsEquiv b p)

/-- **The principal levels are open** in `G(𝔸_f)`. -/
theorem isOpen_principalLevel (N : ℕ) [NeZero N] :
    IsOpen (L.principalLevel b N : Set (FiniteAdelicPoints ℤ ℚ (L.genericFiber b))) :=
  IntegralModel.isOpen_principalLevel _ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))

/-- **The principal levels are compact.** -/
theorem isCompact_principalLevel (N : ℕ) :
    IsCompact (L.principalLevel b N : Set (FiniteAdelicPoints ℤ ℚ (L.genericFiber b))) := by
  have (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact IntegralModel.isCompact_principalLevel _ _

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
    (EquivariantSimilitude.adjoin_blockMatrix_union_antipode_blockMatrix ℤ n _ _) (v := v) hp
    (Ideal.mem_span_singleton_self _) hm
    (Ideal.span_singleton_le_span_singleton.mpr (Int.natCast_dvd_natCast.mpr hdvd))

/-! ### Independence of the basis -/

section Basis

variable (b' : Module.Basis (Fin n) ℤ L.lattice)

/-- **The finite adelic points do not depend on the basis**: the isomorphism of topological groups
between the finite adelic points of the similitude group for two bases, induced by
`SymplecticOLattice.coordinateIso`. It is the identity on integral similitudes
(`finiteAdelicPointsCongr_integralSimilitudeEmbedding`), and these isomorphisms are compatible with
each other (`finiteAdelicPointsCongr_refl`, `finiteAdelicPointsCongr_symm`,
`finiteAdelicPointsCongr_trans`). -/
def finiteAdelicPointsCongr : FiniteAdelicPoints ℤ ℚ (L.genericFiber b) ≃ₜ*
    FiniteAdelicPoints ℤ ℚ (L.genericFiber b') :=
  BialgEquiv.mapDomainContinuousMulEquiv (_root_.CommHopfAlgCat.ofIso
    ((CommHopfAlgCat.baseChangeFunctor (K := ℚ)).mapIso (L.coordinateIso b b')))

-- See the comment on `finiteAdelicPoints_ext`.
attribute [-instance] AddCommGroup.toIntModule in
/-- Change of basis on finite adelic points is composition with `SymplecticOLattice.coordinateIso`
on the coordinate rings over `ℤ`. -/
@[simp]
theorem finiteAdelicPointsCongr_apply_one_tmul (g : FiniteAdelicPoints ℤ ℚ (L.genericFiber b))
    (h : L.coordinate b') : (L.finiteAdelicPointsCongr b b' g).ofConv (1 ⊗ₜ[ℤ] h) =
      g.ofConv (1 ⊗ₜ[ℤ] (L.coordinateIso b b').hom.hom h) := by
  rw [finiteAdelicPointsCongr, BialgEquiv.mapDomainContinuousMulEquiv_apply,
    CommHopfAlgCat.coe_ofIso, CategoryTheory.Functor.mapIso_hom]
  refine (BialgHom.mapDomain_apply_apply _ g _).trans (congrArg g.ofConv ?_)
  exact CommHopfAlgCat.baseChangeMap_apply_tmul (K := ℚ) (L.coordinateIso b b').hom 1 h

/-- The change of basis from a basis to itself is the identity. -/
@[simp]
theorem finiteAdelicPointsCongr_refl : L.finiteAdelicPointsCongr b b =
    ContinuousMulEquiv.refl (FiniteAdelicPoints ℤ ℚ (L.genericFiber b)) :=
  ContinuousMulEquiv.ext fun g ↦ L.finiteAdelicPoints_ext b fun h ↦ by
    have hid : (Iso.refl (L.coordinate b)).hom.hom h = h := _root_.CommHopfAlgCat.id_apply _ h
    rw [finiteAdelicPointsCongr_apply_one_tmul, coordinateIso_refl, hid,
      ContinuousMulEquiv.refl_apply]

/-- Changes of basis compose. -/
@[simp]
theorem finiteAdelicPointsCongr_trans (b'' : Module.Basis (Fin n) ℤ L.lattice) :
    (L.finiteAdelicPointsCongr b b').trans (L.finiteAdelicPointsCongr b' b'') =
      L.finiteAdelicPointsCongr b b'' :=
  ContinuousMulEquiv.ext fun g ↦ L.finiteAdelicPoints_ext b'' fun h ↦ by
    rw [ContinuousMulEquiv.trans_apply, finiteAdelicPointsCongr_apply_one_tmul,
      finiteAdelicPointsCongr_apply_one_tmul, finiteAdelicPointsCongr_apply_one_tmul,
      ← L.coordinateIso_hom_comp_coordinateIso_hom b b' b'', _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply]

/-- Changes of basis compose, applied to a finite adelic point. -/
@[simp]
theorem finiteAdelicPointsCongr_finiteAdelicPointsCongr (b'' : Module.Basis (Fin n) ℤ L.lattice)
    (g : FiniteAdelicPoints ℤ ℚ (L.genericFiber b)) :
    L.finiteAdelicPointsCongr b' b'' (L.finiteAdelicPointsCongr b b' g) =
      L.finiteAdelicPointsCongr b b'' g :=
  DFunLike.congr_fun (L.finiteAdelicPointsCongr_trans b b' b'') g

/-- The inverse of a change of basis is the change of basis in the other direction. -/
@[simp]
theorem finiteAdelicPointsCongr_symm :
    (L.finiteAdelicPointsCongr b b').symm = L.finiteAdelicPointsCongr b' b :=
  ContinuousMulEquiv.ext fun g ↦ (L.finiteAdelicPointsCongr b b').symm_apply_eq.mpr <| by
    rw [finiteAdelicPointsCongr_finiteAdelicPointsCongr, finiteAdelicPointsCongr_refl,
      ContinuousMulEquiv.refl_apply]

/-- Change of basis is the identity on the similitudes over the integral finite adeles. -/
@[simp]
theorem finiteAdelicPointsCongr_integralSimilitudeEmbedding
    (p : L.similitudePoints (integralAdeles ℤ ℚ)) :
    L.finiteAdelicPointsCongr b b' (L.integralSimilitudeEmbedding b p) =
      L.integralSimilitudeEmbedding b' p := by
  refine L.finiteAdelicPoints_ext b' fun h ↦ ?_
  rw [finiteAdelicPointsCongr_apply_one_tmul, integralSimilitudeEmbedding_apply_one_tmul,
    integralSimilitudeEmbedding_apply_one_tmul]
  -- The point attached to `p` in the basis `b'` is that in the basis `b`, composed with the change
  -- of basis.
  have hp := (MulEquiv.eq_symm_apply _).mpr ((L.coordinatePoints_coordinateIso b b'
    ((L.coordinatePoints b (integralAdeles ℤ ℚ)).symm p)).trans (MulEquiv.apply_symm_apply _ p))
  rw [← hp]
  exact congrArg _ (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ _ h).symm

/-- **The principal levels do not depend on the basis**: change of basis carries `K(N)` to
`K(N)`. -/
@[simp]
theorem map_finiteAdelicPointsCongr_principalLevel (N : ℕ) :
    (L.principalLevel b N).map ((L.finiteAdelicPointsCongr b b' :
        FiniteAdelicPoints ℤ ℚ (L.genericFiber b) ≃* FiniteAdelicPoints ℤ ℚ (L.genericFiber b')) :
          FiniteAdelicPoints ℤ ℚ (L.genericFiber b) →* FiniteAdelicPoints ℤ ℚ (L.genericFiber b')) =
      L.principalLevel b' N := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [principalLevel_zero, principalLevel_zero, Subgroup.map_bot]
  have : NeZero N := ⟨hN⟩
  rw [← map_ker_similitudeReduction, ← map_ker_similitudeReduction, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun p ↦ L.finiteAdelicPointsCongr_integralSimilitudeEmbedding b b' p

end Basis

end TauCeti.SymplecticOLattice
