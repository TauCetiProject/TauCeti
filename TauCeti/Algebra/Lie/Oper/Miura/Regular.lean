/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Lie.Derivation.Gauge.Horizontal
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The regular Miura transformation

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero. Let `𝔫` be the sum of the eigenspaces of `ad h` at the integers `≥ 1`, let
`𝔤₀` be the centralizer of `h`, and let `R` be a commutative `K`-algebra. This file describes the
fibres of the Miura transformation for the differential algebra `R⟦X⟧` with the derivation
`δ = d/dX`, that is, for opers on the formal disc.

A Miura structure in generic position on the oper `d/dX + a` is an element `x ∈ R⟦X⟧ ⊗ 𝔫` whose
exponential gauge transformation carries `d/dX + a` to a connection with coefficients of nonpositive
weight. The generic position is required on the whole disc, or equivalently at `X = 0`. Such an `x`
is determined by its value `x(0) ∈ R ⊗ 𝔫`, which is arbitrary
(`IsSl2Triple.bijOn_constantCoeff_expGauge`).

Suppose now that `1` is not an eigenvalue of `ad h`. This holds for a principal triple
(`RootPairing.Base.eigenspace_ad_twoWeylVector_flip_one_eq_bot`). Then `𝔫` is the sum of the
eigenspaces at the integers `≥ 2`, and the gauge transformations in the definition of the Miura
transformation are those by the exponentials of such elements. Hence the solutions
`u ∈ R⟦X⟧ ⊗ 𝔤₀` of the equation `t.miura δ u = q` are parametrized by `R ⊗ 𝔫`
(`IsSl2Triple.miuraFiberEquiv`). For a principal triple, `exp` identifies `R ⊗ 𝔫` with the
`R`-points of the unipotent radical `N` of a Borel subgroup, and these are the points of the open
cell of the flag variety. In particular every fibre has a point: the regular Miura transformation is
surjective over every `R` (`IsSl2Triple.exists_miura_eq`).

If `1` is an eigenvalue of `ad h`, then the gauge transformations of weight at least `2` do not
suffice: if `a` has weight at least `1`, then they do not change its component of weight `1`.

## Main definitions

* `IsSl2Triple.miuraFiberEquiv`: the bijection between `R ⊗ 𝔫` and a fibre of the regular Miura
  transformation.

## Main results

* `IsSl2Triple.bijOn_constantCoeff_expGauge`: a generic Miura structure on an oper on the formal
  disc is determined by its value at `X = 0`, and all values occur.
* `IsSl2Triple.miuraFiberEquiv_eq_iff`: the characterization of the bijection.
* `IsSl2Triple.map_miuraFiberEquiv`: the bijection is natural in the coefficients.
* `IsSl2Triple.exists_miura_eq`: the regular Miura transformation is surjective, and
  `IsSl2Triple.exists_normalFormCoordinates_sliceConnection_eq`, in coordinates.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct PowerSeries

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f)
  {R : Type*} [CommRing R] [Algebra K R]

include t in
/-- **Generic Miura structures on the formal disc are determined at the origin.** Let `d/dX + a` be
a connection on the formal disc. Then `x(0)`, for an `x ∈ R⟦X⟧ ⊗ 𝔤` of weight at least `1` whose
exponential carries `d/dX + a` to a connection with coefficients of nonpositive weight, is an
arbitrary element of `R ⊗ 𝔤` of weight at least `1`, and it determines `x`. -/
theorem bijOn_constantCoeff_expGauge (a : R⟦X⟧ ⊗[K] 𝔤) :
    Set.BijOn (ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id)
      {x | x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 1).baseChange R⟦X⟧ ∧
        (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x a ∈
          ((LieFiltration.ofEigenspaceAd K (-h)).layer 0).baseChange R⟦X⟧}
      (((LieFiltration.ofEigenspaceAd K h).layer 1).baseChange R : Set (R ⊗[K] 𝔤)) := by
  let F := LieFiltration.ofEigenspaceAd K h
  let 𝔫 : LieSubalgebra K 𝔤 :=
    { F.layer 1 with lie_mem' := fun hx hy ↦ F.antitone (by norm_num) (F.lie_mem hx hy) }
  have hmem {x : R⟦X⟧ ⊗[K] 𝔤} (hx : x ∈ (F.layer 1).baseChange R⟦X⟧) :
      ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id x ∈
        (F.layer 1).baseChange R :=
    ExtendScalars.map_mem_baseChange _ (f := LieHom.id) (p := F.layer 1) (q := F.layer 1)
      (fun _ h ↦ h) hx
  have key (x₀ : R ⊗[K] 𝔤) (hx₀ : x₀ ∈ (F.layer 1).baseChange R) :=
    IsCompl.existsUnique_mem_baseChange_expGauge_mem (𝔫 := 𝔫)
      (by simpa using t.isCompl_ofEigenspaceAd_layer_layer_neg 0) (R := R)
      (fun x hx ↦ t.isNilpotent_ad_of_mem_baseChange_layer one_pos hx) a hx₀
  refine ⟨fun x hx ↦ hmem hx.1, fun x hx y hy hxy ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · exact (key _ (hmem hy.1)).unique ⟨hx.1, hxy, hx.2⟩ ⟨hy.1, rfl, hy.2⟩
  · obtain ⟨x, ⟨hx, hx₀, hxa⟩, -⟩ := key x₀ hx₀
    exact ⟨x, ⟨hx, hxa⟩, hx₀⟩

include t in
/-- If `1` is not an eigenvalue of `ad h`, then the weights `≥ 1` in
`IsSl2Triple.bijOn_constantCoeff_expGauge` are weights `≥ 2`. -/
private theorem bijOn_constantCoeff_expGauge_layer_two (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    (a : R⟦X⟧ ⊗[K] 𝔤) :
    Set.BijOn (ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id)
      {x | x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧ ∧
        (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x a ∈
          ((LieFiltration.ofEigenspaceAd K (-h)).layer 0).baseChange R⟦X⟧}
      (((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R : Set (R ⊗[K] 𝔤)) := by
  have h12 : (LieFiltration.ofEigenspaceAd K h).layer 1 =
      (LieFiltration.ofEigenspaceAd K h).layer 2 := by
    rw [LieFiltration.ofEigenspaceAd_layer_eq_eigenspace_sup, Int.cast_one, h1, bot_sup_eq,
      one_add_one_eq_two]
  exact h12 ▸ t.bijOn_constantCoeff_expGauge a

include t in
private theorem one_tmul_f_add_sub_mem_layer_zero {q : R⟦X⟧ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧) :
    (1 : R⟦X⟧) ⊗ₜ[K] f + q - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⟦X⟧ := by
  rw [add_sub_cancel_left]
  exact Submodule.baseChange_mono R⟦X⟧ t.ker_ad_e_le_layer_zero hq

/-- The solutions `u ∈ R⟦X⟧ ⊗ 𝔤₀` of the equation `t.miura δ u = q` as gauge transforms of the
connection `d/dX + f + q`. -/
private theorem bijOn_expGauge_add_sub {q : R⟦X⟧ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧) :
    Set.BijOn (fun x ↦ (Lie.Derivation.ofDerivation 𝔤
        (PowerSeries.derivative.restrictScalars K)).expGauge x (1 ⊗ₜ f + q) - 1 ⊗ₜ f)
      {x | x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧ ∧
        (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x
          (1 ⊗ₜ f + q) ∈ ((LieFiltration.ofEigenspaceAd K (-h)).layer 0).baseChange R⟦X⟧}
      {u | u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧ ∧
        t.miura (PowerSeries.derivative.restrictScalars K) u = q} := by
  have hq' := t.one_tmul_f_add_sub_mem_layer_zero hq
  have h := t.bijOn_expGauge_sub (PowerSeries.derivative.restrictScalars K) hq'
  rwa [← t.miura_def, t.miura_eq_self_of_mem_ker_ad_e _ hq] at h

/-- **The fibres of the regular Miura transformation.** Suppose that `1` is not an eigenvalue of
`ad h`, and let `q ∈ R⟦X⟧ ⊗ ker (ad e)`. The solutions `u ∈ R⟦X⟧ ⊗ 𝔤₀` of the equation
`t.miura δ u = q`, with `δ = d/dX`, correspond to the elements of `R ⊗ 𝔤` of weight at least `2`: to
`x₀` corresponds the `u` such that `d/dX + f + u` is the gauge transform of `d/dX + f + q` by the
exponential of an `x` of weight at least `2` with `x(0) = x₀`
(`IsSl2Triple.miuraFiberEquiv_eq_iff`).

For a principal triple the elements `x₀` are the points of the nilradical `𝔫` of a Borel subalgebra,
which the exponential identifies with the unipotent radical of the Borel subgroup. -/
noncomputable def miuraFiberEquiv (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥) {q : R⟦X⟧ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧) :
    ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R ≃
      {u | u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧ ∧
        t.miura (PowerSeries.derivative.restrictScalars K) u = q} :=
  ((t.bijOn_constantCoeff_expGauge_layer_two h1 (1 ⊗ₜ f + q)).equiv _).symm.trans
    ((t.bijOn_expGauge_add_sub hq).equiv _)

/-- The solution `u` that corresponds to `x₀` is characterized by an element `x` of weight at least
`2` with `x(0) = x₀` whose exponential carries `d/dX + f + q` to `d/dX + f + u`. -/
theorem miuraFiberEquiv_eq_iff (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥) {q : R⟦X⟧ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧)
    {x₀ : ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R}
    {u : {u | u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧ ∧
      t.miura (PowerSeries.derivative.restrictScalars K) u = q}} :
    t.miuraFiberEquiv h1 hq x₀ = u ↔
      ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧,
        ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id x = (x₀ : R ⊗[K] 𝔤) ∧
        (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x
          (1 ⊗ₜ f + q) = 1 ⊗ₜ f + (u : R⟦X⟧ ⊗[K] 𝔤) := by
  -- The values of these equivalences are those of the bijections, by definition.
  let E₀ := (t.bijOn_constantCoeff_expGauge_layer_two h1 (R := R) (1 ⊗ₜ f + q)).equiv _
  let E := (t.bijOn_expGauge_add_sub hq).equiv _
  obtain ⟨x, rfl⟩ := E.surjective u
  have hx : (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge
      (x : R⟦X⟧ ⊗[K] 𝔤) (1 ⊗ₜ f + q) = 1 ⊗ₜ f + (E x : R⟦X⟧ ⊗[K] 𝔤) :=
    (add_sub_cancel _ _).symm
  have h₀ : t.miuraFiberEquiv h1 hq x₀ = E x ↔ E₀ x = x₀ :=
    E.injective.eq_iff.trans (E₀.symm_apply_eq.trans eq_comm)
  rw [h₀]
  refine ⟨fun h ↦ ⟨x, x.property.1, congrArg Subtype.val h, hx⟩, fun ⟨y, hy, hy₀, hyx⟩ ↦ ?_⟩
  have hq' := t.one_tmul_f_add_sub_mem_layer_zero hq
  have hyS := t.eq_of_expGauge_sub_expGauge_mem_ker_ad_e (PowerSeries.derivative.restrictScalars K)
    hq' hy x.property.1 (by rw [hyx, hx, sub_self]; exact zero_mem _)
  exact Subtype.ext (hy₀ ▸ hyS ▸ rfl)

/-- **The fibres of the regular Miura transformation are natural in the coefficients.** Let
`g : R → S` be a homomorphism that carries `q` to `q'` and `x₀` to `x₀'`. It carries the point of
the fibre over `q` that corresponds to `x₀` to the point of the fibre over `q'` that corresponds to
`x₀'`. -/
theorem map_miuraFiberEquiv (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥) {S : Type*} [CommRing S]
    [Algebra K S] (g : R →ₐ[K] S) {q : R⟦X⟧ ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧)
    {q' : S⟦X⟧ ⊗[K] 𝔤} (hq' : q' ∈ (ad K 𝔤 e).ker.baseChange S⟦X⟧)
    (hqq' : ExtendScalars.map (PowerSeries.mapAlgHom g) LieHom.id q = q')
    {x₀ : ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R}
    {x₀' : ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange S}
    (hx₀ : ExtendScalars.map g LieHom.id (x₀ : R ⊗[K] 𝔤) = x₀') :
    ExtendScalars.map (PowerSeries.mapAlgHom g) LieHom.id
      (t.miuraFiberEquiv h1 hq x₀ : R⟦X⟧ ⊗[K] 𝔤) = t.miuraFiberEquiv h1 hq' x₀' := by
  have hg := PowerSeries.derivative_restrictScalars_mapAlgHom g
  obtain ⟨u, hu⟩ : ∃ u, t.miuraFiberEquiv h1 hq x₀ = u := ⟨_, rfl⟩
  obtain ⟨x, hx, hx0, hxu⟩ := (t.miuraFiberEquiv_eq_iff h1 hq).1 hu
  have hgu : ExtendScalars.map (PowerSeries.mapAlgHom g) LieHom.id (u : R⟦X⟧ ⊗[K] 𝔤) ∈
      {u | u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange S⟦X⟧ ∧
        t.miura (PowerSeries.derivative.restrictScalars K) u = q'} := by
    refine ⟨ExtendScalars.map_mem_baseChange _ le_rfl u.property.1, ?_⟩
    rw [← t.map_miura _ hg (Submodule.baseChange_mono _
      (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h) u.property.1),
      u.property.2, hqq']
  have hgx : ExtendScalars.map (PowerSeries.mapAlgHom g) LieHom.id x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange S⟦X⟧ :=
    ExtendScalars.map_mem_baseChange _ le_rfl hx
  rw [hu]
  refine congrArg Subtype.val ((t.miuraFiberEquiv_eq_iff h1 hq' (u := ⟨_, hgu⟩)).2
    ⟨_, hgx, ?_, ?_⟩).symm
  · have hcomp : (PowerSeries.constantCoeffAlgHom K).comp (PowerSeries.mapAlgHom g) =
        g.comp (PowerSeries.constantCoeffAlgHom K) :=
      AlgHom.ext fun F ↦ by simp [PowerSeries.mapAlgHom_apply]
    rw [ExtendScalars.map_map, hcomp, ← ExtendScalars.map_map, hx0, hx₀]
  · have h := congrArg (ExtendScalars.map (PowerSeries.mapAlgHom g) LieHom.id) hxu
    rw [Derivation.map_expGauge_of_isNilpotent _ hg
      (t.isNilpotent_ad_of_mem_baseChange_layer two_pos hx), map_add, map_add, hqq'] at h
    simpa using h

/-- **The regular Miura transformation is surjective.** If `1` is not an eigenvalue of `ad h`, then
over every commutative `K`-algebra `R` each `q ∈ R⟦X⟧ ⊗ ker (ad e)` is the Miura transform of some
`u ∈ R⟦X⟧ ⊗ 𝔤₀`. No extension of `R` is needed. -/
theorem exists_miura_eq (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥) {q : R⟦X⟧ ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧) :
    ∃ u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧,
      t.miura (PowerSeries.derivative.restrictScalars K) u = q :=
  (t.miuraFiberEquiv h1 hq 0).exists_of_subtype

/-- **The regular Miura transformation is surjective, in coordinates.** Let `1` not be an eigenvalue
of `ad h` and let the span of the `a i` contain the centralizer of `h`. Then every family `q` of
power series consists of the coordinates of the normal form of `d/dX + f + ∑ i, y i ⊗ a i` for some
family `y`. -/
theorem exists_normalFormCoordinates_sliceConnection_eq {μ ν : Type*} [Fintype μ]
    [Fintype ν] (p : Module.Basis ν K (ad K 𝔤 e).ker) (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    {a : μ → 𝔤} (ha : (ad K 𝔤 h).eigenspace 0 ≤ Submodule.span K (Set.range a)) (q : ν → R⟦X⟧) :
    ∃ y : μ → R⟦X⟧, t.normalFormCoordinates (PowerSeries.derivative.restrictScalars K) p
      (sliceConnection f a y) = q := by
  obtain ⟨u, hu, huq⟩ := t.exists_miura_eq h1 (q := ∑ j, q j ⊗ₜ[K] (p j : 𝔤))
    (sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property)
  replace hu := Submodule.baseChange_mono _ ha hu
  rw [Submodule.baseChange_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun]
    at hu
  obtain ⟨y, rfl⟩ := hu
  refine ⟨y, t.normalFormCoordinates_eq _ p ?_⟩
  rw [sliceConnection_def _ _ q, ← huq, t.one_tmul_f_add_miura, sliceConnection_def]
  simp [TensorProduct.smul_tmul']

end IsSl2Triple
