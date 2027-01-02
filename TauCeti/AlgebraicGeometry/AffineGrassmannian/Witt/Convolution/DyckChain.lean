/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Convolution.Minuscule
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RankTwo.DyckChain
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Dyck chains in the zero fibre of the minuscule convolution map

Let `k` be a commutative ring and `p` a prime. For `h : ℕ → ℕ`, we define a locus in the chains
`Λ₀, Λ₁, …, Λ_d` of minuscule steps in the Witt vector affine Grassmannian of `GL₂`, which begin
with the standard lattice (`TauCeti.AffineGrassmannian.wittMinusculeChains`): the *Dyck chains of
shape `h`*. Its equations are `Λ_j = p ^ ((j - i)/2) Λ_i` for the level chords `(i, j)` of `h`.
Here `(j - i)/2` is the division of natural numbers, which rounds down. It is exact if `h` is a Dyck
height function, as then `j - i` is even for each level chord.

The zero fibre `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber` is the fibre of the convolution
map of `GL₂` for `2 n` minuscule steps over the central lattice `p ^ n Λ₀`. We show that it is the
union, on points over perfect domains, of the loci for the height functions of the Dyck words of
semilength `n`. Each of these loci is closed. They are not contained in each other, and this can be
tested on the points over any infinite perfect `k`-algebra with `p = 0`, where no locus is even
covered by the others. Such an algebra exists if `p` is not a unit in `k`, and then there are
`catalan n` of these loci: one for `n = 0` and `n = 1`, and two for `n = 2`. Neither the loci nor
their number depends on a ring of coefficients for sheaves.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDyckChains`: the locus of Dyck chains of a given shape.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittDyckChains`: the equations of the locus of Dyck chains.
* `TauCeti.AffineGrassmannian.wittDyckChains_congr`: the locus only depends on `h 0, …, h d`.
* `TauCeti.AffineGrassmannian.init_mem_wittDyckChains`,
  `TauCeti.AffineGrassmannian.mem_wittDyckChains_succ_iff_of_up` and
  `TauCeti.AffineGrassmannian.mem_wittDyckChains_succ_iff_of_down`: removing the last lattice of a
  Dyck chain, and the condition on the last lattice.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber_obj_eq_iUnion`: the decomposition of the zero
  fibre.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittDyckChains_iff`: the loci of Dyck chains are
  closed in the product of affine Grassmannians.
* `TauCeti.AffineGrassmannian.exists_mem_wittDyckChains_height_forall_eq`: over an infinite perfect
  algebra, each Dyck word of semilength `n` has a Dyck chain which is not in the locus of any other
  Dyck word of semilength `n`.
* `TauCeti.AffineGrassmannian.wittDyckChains_height_obj_subset_biUnion_iff`: over such an algebra,
  the locus of a Dyck word is not covered by the loci of other Dyck words of the same semilength.
* `TauCeti.AffineGrassmannian.wittDyckChains_height_le_height_iff`: the loci of two different Dyck
  words of the same semilength `n` are not contained in each other.
* `TauCeti.AffineGrassmannian.card_range_wittDyckChains_height`: the number of loci for the Dyck
  words of semilength `n` is `catalan n`.

## References

* M. Fontaine, J. Kamnitzer and G. Kuperberg, *Buildings, spiders, and geometric Satake*,
  Compos. Math. 149 (2013), for the fibres of convolution maps in equal characteristic.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), for convolution in the Witt vector affine Grassmannian.
-/

public section

open CategoryTheory Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints
  TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ} {h : ℕ → ℕ} {d : ℕ}
  {S : PerfectFpAlgCat.{w} p k}

local notation "𝕎" => WittVector p

/-- The lattices of rank two over `W(A)`. -/
local notation "Lat(" A ")" => ProjectiveLattice (WittVector p A)
  (Localization.Away (p : WittVector p A)) (Fin 2 → Localization.Away (p : WittVector p A))

/-! ### The loci -/

variable (p k h d) in
/-- **The Dyck chains of shape `h`** in the Witt vector affine Grassmannian of `GL₂`: the chains
`Λ₀, …, Λ_d` of minuscule steps, beginning with the standard lattice, such that `Λ_i` and `Λ_j` are
in relative position `(m, m)` whenever `(i, j)` is a level chord of `h`, for the natural number
quotient `m = (j - i)/2`, rounded down. By `TauCeti.AffineGrassmannian.mem_wittDyckChains` the last
condition is the equation `Λ_j = p ^ m Λ_i`, and by
`TauCeti.AffineGrassmannian.mem_wittDyckChains_iff_forall_perfectField` the chains are those which
are Dyck chains of shape `h` (`TauCeti.ProjectiveLattice.IsDyckChain`) at every perfect field
point. -/
noncomputable def wittDyckChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittMinusculeChains p k d ⊓ wittRelativePositionLELocus
    (fun (x : {x : Fin (d + 1) × Fin (d + 1) // IsLevelChord h x.1 x.2}) _ ↦
      (((x.val.2 - x.val.1 : ℕ) / 2 : ℕ) : ℤ))
    (fun x ↦ FunctorToTypes.pi.π _ x.val.1) fun x ↦ FunctorToTypes.pi.π _ x.val.2

variable {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p S.obj)
  (Localization.Away (p : WittVector p S.obj)) (Fin 2 → Localization.Away (p : WittVector p S.obj))}

/-- **Equations for the Dyck chains.** A tuple `Λ₀, …, Λ_d` of lattices over a perfect algebra is a
point of `TauCeti.AffineGrassmannian.wittDyckChains` exactly when `Λ₀` is the standard lattice,
`Λ_i` and `Λ_{i+1}` are in relative position `(1, 0)`, and `Λ_j = p ^ ((j - i)/2) Λ_i` for all level
chords `(i, j)` of `h`. The quotient `(j - i)/2` is a natural number, rounded down. -/
@[simp↓]
theorem mem_wittDyckChains : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      (∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
      ∀ i j : Fin (d + 1), IsLevelChord h i j → Λ j =
        GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^
            (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i := by
  have := S.property.perfectRing
  have key (Γ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor p 2 k).obj S) : Γ ∈ (wittDyckChains p k h d).obj S ↔
        Γ ∈ (wittMinusculeChains p k d).obj S ∧ ∀ i j : Fin (d + 1), IsLevelChord h i j →
          HasWittRelativePositionLE (fun _ ↦ (((j - i : ℕ) / 2 : ℕ) : ℤ)) (Γ i) (Γ j) := by
    simp only [wittDyckChains, Subfunctor.min_obj, Set.mem_inter_iff,
      mem_wittRelativePositionLELocus, FunctorToTypes.pi.π_app_apply, Subtype.forall, Prod.forall]
  exact (key Λ).trans <| (and_congr mem_wittMinusculeChains <| forall₃_congr fun _ _ _ ↦
    hasWittRelativePositionLE_const_iff S.property.natCast_eq_zero _).trans and_assoc

/-- Only the values of `h` on `0, …, d` matter for the locus of Dyck chains of `d` steps. -/
theorem wittDyckChains_congr {h' : ℕ → ℕ} (hh : ∀ k ≤ d, h k = h' k) :
    wittDyckChains.{w} p k h d = wittDyckChains p k h' d := by
  ext S Λ
  refine mem_wittDyckChains.trans (Iff.trans ?_ mem_wittDyckChains.symm)
  have key (i j : Fin (d + 1)) : IsLevelChord h i j ↔ IsLevelChord h' i j :=
    ⟨fun H ↦ H.congr fun l hl ↦ hh l (hl.2.trans j.is_le),
      fun H ↦ H.congr fun l hl ↦ (hh l (hl.2.trans j.is_le)).symm⟩
  simp only [key]

/-- The chains in `TauCeti.AffineGrassmannian.wittDyckChains` are those which begin with the
standard lattice and are Dyck chains of shape `h` at every perfect field point. -/
theorem mem_wittDyckChains_iff_forall_perfectField : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ) :=
  mem_wittDyckChains.trans <| and_congr_right fun _ ↦
    ⟨fun H _ _ _ _ φ ↦ ⟨fun i ↦ hasWittRelativePosition_iff.1 (H.1 i) φ, fun i j hij ↦
        (eq_scalar_smul_iff_forall_perfectField S.property.natCast_eq_zero _).1 (H.2 i j hij) φ⟩,
      fun H ↦ ⟨fun i ↦ hasWittRelativePosition_iff.2 fun _ _ _ _ φ ↦ (H φ).step i, fun i j hij ↦
        (eq_scalar_smul_iff_forall_perfectField S.property.natCast_eq_zero _).2 fun _ _ _ _ φ ↦
          (H φ).eq_smul i j hij⟩⟩

/-- A Dyck chain of lattices over `W(S)` which begins with the standard lattice is a point of
`TauCeti.AffineGrassmannian.wittDyckChains` over `S`. Over a perfect field the converse holds
(`TauCeti.AffineGrassmannian.mem_wittDyckChains_field_iff`). -/
theorem mem_wittDyckChains_of_isDyckChain
    (h0 : Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2))
    (hΛ : IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) h Λ) :
    Λ ∈ (wittDyckChains p k h d).obj S :=
  mem_wittDyckChains.2 ⟨h0, fun i ↦ hasWittRelativePosition_iff.2 fun _ _ _ _ φ ↦
    (hΛ.step i).awayNatCastBaseChange (WittVector.map φ) _, hΛ.eq_smul⟩

/-- Over a perfect field, the points are the Dyck chains which begin with the standard lattice. -/
theorem mem_wittDyckChains_field_iff {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : Fin (d + 1) → Lat(K)} :
    Λ ∈ (wittDyckChains p k h d).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      Λ 0 = standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2) ∧
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h Λ := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  refine ⟨fun hΛ ↦ ?_, fun H ↦ mem_wittDyckChains_of_isDyckChain H.1 H.2⟩
  obtain ⟨h0, hstep, hchord⟩ := mem_wittDyckChains.1 hΛ
  exact ⟨h0, fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.1 (hstep i), hchord⟩

/-! ### Removing the last lattice -/

/-- The tuple `Λ` without its last lattice is a point of the locus of Dyck chains exactly when `Λ₀`
is the standard lattice and, at every perfect field point, the base change of `Λ` is a Dyck chain
after its last lattice is removed. -/
private theorem init_mem_wittDyckChains_iff {Λ : Fin (d + 1 + 1) → Lat(S.obj)} :
    Fin.init Λ ∈ (wittDyckChains p k h d).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
          IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h
            (Fin.init fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) := by
  simp only [mem_wittDyckChains_iff_forall_perfectField, Fin.init_def, Fin.castSucc_zero]

/-- A Dyck chain remains one if the last lattice is removed. -/
theorem init_mem_wittDyckChains {Λ : Fin (d + 1 + 1) → Lat(S.obj)}
    (hΛ : Λ ∈ (wittDyckChains p k h (d + 1)).obj S) :
    Fin.init Λ ∈ (wittDyckChains p k h d).obj S :=
  have H := mem_wittDyckChains_iff_forall_perfectField.1 hΛ
  init_mem_wittDyckChains_iff.2 ⟨H.1, fun _ _ _ _ φ ↦ (H.2 φ).init⟩

/-- If `h` goes up at the last step, a chain is a Dyck chain exactly when it is one without its last
lattice and the last step is of type `(1, 0)`. -/
theorem mem_wittDyckChains_succ_iff_of_up {Λ : Fin (d + 1 + 1) → Lat(S.obj)}
    (hd : h d < h (d + 1)) :
    Λ ∈ (wittDyckChains p k h (d + 1)).obj S ↔
      Fin.init Λ ∈ (wittDyckChains p k h d).obj S ∧
        HasWittRelativePosition (Pi.single 0 1 : Fin 2 → ℤ) (Λ (Fin.last d).castSucc)
          (Λ (Fin.last (d + 1))) := by
  refine ⟨fun hΛ ↦ ⟨init_mem_wittDyckChains hΛ, ?_⟩, fun ⟨hΛ, hl⟩ ↦ ?_⟩
  · simpa only [Fin.succ_last] using (mem_wittDyckChains.1 hΛ).2.1 (Fin.last d)
  · have H := init_mem_wittDyckChains_iff.1 hΛ
    exact mem_wittDyckChains_iff_forall_perfectField.2 ⟨H.1, fun _ _ _ _ φ ↦
      (isDyckChain_succ_iff_of_up hd).2 ⟨H.2 φ, hasWittRelativePosition_iff.1 hl φ⟩⟩

/-- If the Dyck height function `h` goes down at the last step, a chain is a Dyck chain exactly when
it is one without its last lattice and the equation for a level chord `(i, d + 1)` with `i ≤ d`
holds. Such a chord exists by `TauCeti.exists_isLevelChord_of_down`, and its equation determines the
last lattice. -/
theorem mem_wittDyckChains_succ_iff_of_down {Λ : Fin (d + 1 + 1) → Lat(S.obj)}
    (hh : IsDyckHeight h d) (hd : h d = h (d + 1) + 1) {i : Fin (d + 1)}
    (hi : IsLevelChord h i (d + 1)) :
    Λ ∈ (wittDyckChains p k h (d + 1)).obj S ↔
      Fin.init Λ ∈ (wittDyckChains p k h d).obj S ∧
        Λ (Fin.last (d + 1)) = GeneralLinearGroup.scalar (Fin 2)
          ((IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^
              (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i.castSucc := by
  refine ⟨fun hΛ ↦ ⟨init_mem_wittDyckChains hΛ, ?_⟩, fun ⟨hΛ, hl⟩ ↦ ?_⟩
  · simpa using (mem_wittDyckChains.1 hΛ).2.2 i.castSucc (Fin.last (d + 1)) (by simpa using hi)
  · have H := init_mem_wittDyckChains_iff.1 hΛ
    exact mem_wittDyckChains_iff_forall_perfectField.2 ⟨H.1, fun _ _ _ _ φ ↦
      (isDyckChain_succ_iff_of_down hh hd hi).2
        ⟨H.2 φ, (eq_scalar_smul_iff_forall_perfectField S.property.natCast_eq_zero _).1 hl φ⟩⟩

/-! ### The loci in the zero fibre -/

/-- The Dyck chains of every shape are chains of minuscule steps. -/
theorem wittDyckChains_le_wittMinusculeChains :
    wittDyckChains.{w} p k h d ≤ wittMinusculeChains p k d :=
  inf_le_left

/-- The Dyck chains for the height function of a Dyck word of semilength `n` are contained in the
zero fibre. -/
theorem wittDyckChains_height_le_wittMinusculeZeroFiber {q : DyckWord} (hq : q.semilength = n) :
    wittDyckChains.{w} p k q.height (2 * n) ≤ wittMinusculeZeroFiber p k n := by
  intro S Λ hΛ
  obtain ⟨h0, hstep, hchord⟩ := mem_wittDyckChains.1 hΛ
  have hc : IsLevelChord q.height 0 (2 * n) :=
    ⟨Nat.zero_le _, q.height_zero.trans (q.height_eq_zero (by rw [hq])).symm,
      fun l _ ↦ q.height_zero.trans_le (Nat.zero_le _)⟩
  refine mem_wittMinusculeZeroFiber.2 ⟨h0, hstep, (hchord 0 (Fin.last _) ?_).trans (by simp)⟩
  simpa only [Fin.val_zero, Fin.val_last] using hc

/-- **The Dyck chains of shape `h` are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittDyckChains_iff (h : ℕ → ℕ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈
          (wittDyckChains p k h d).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff (exists_ideal_map_mem_wittBasedBoundedChains_iff _ Λ)
    (exists_ideal_map_mem_wittRelativePositionLELocus_iff _ _ _ Λ)

/-- **Decomposition of the zero fibre.** Over a perfect domain, for example a perfect field, the
points of the zero fibre of the minuscule convolution map of `2 n` steps are the union of the Dyck
chains for the Dyck words of semilength `n`. -/
theorem wittMinusculeZeroFiber_obj_eq_iUnion [IsDomain S.obj] :
    (wittMinusculeZeroFiber p k n).obj S =
      ⋃ q : {q : DyckWord // q.semilength = n},
        (wittDyckChains p k q.val.height (2 * n)).obj S := by
  refine Set.Subset.antisymm (fun Λ hΛ ↦ ?_)
    (Set.iUnion_subset fun q ↦ wittDyckChains_height_le_wittMinusculeZeroFiber q.property S)
  -- Embed the domain into a perfect field, where the chain is a Dyck chain.
  obtain ⟨K, hK, φ, hφ⟩ := PerfectFpAlgCat.exists_isField_ker_eq S ⊥
  have hΛ' := (wittMinusculeZeroFiber p k n).map φ hΛ
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  obtain ⟨h0, hstep, hl⟩ := mem_wittMinusculeZeroFiber.1 hΛ'
  obtain ⟨q, hq, hq'⟩ := exists_dyckWord_isDyckChain (WittVector.irreducible p)
    (fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.1 (hstep i)) hl
  -- The locus of Dyck chains is closed, and the kernel of the embedding is zero.
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittDyckChains_iff q.height Λ
  have hI₀ : I ≤ ⊥ := hφ ▸ (hI φ).1 (mem_wittDyckChains_field_iff.2 ⟨h0, hq'⟩)
  have h := (hI (𝟙 S)).2 (hI₀.trans bot_le)
  rw [Functor.map_id_apply] at h
  exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, h⟩

/-! ### The loci of different Dyck words -/

section Infinite

variable [Infinite S.obj] {q : DyckWord}

/-- **Free Dyck chains.** Over an infinite perfect algebra, for example an infinite perfect field,
there is for each Dyck word `q` of semilength `n` a Dyck chain for `q` which is not a Dyck chain for
any other Dyck word of semilength `n`. -/
theorem exists_mem_wittDyckChains_height_forall_eq (hq : q.semilength = n) :
    ∃ Λ ∈ (wittDyckChains p k q.height (2 * n)).obj S,
      ∀ q' : DyckWord, q'.semilength = n →
        Λ ∈ (wittDyckChains p k q'.height (2 * n)).obj S → q' = q := by
  have := S.property.perfectRing
  have : Infinite (𝕎 S.obj ⧸ Ideal.span {(p : 𝕎 S.obj)}) := .of_injective _
    (WittVector.quotientPEquivOfNatCastEqZero S.property.natCast_eq_zero).symm.injective
  obtain ⟨Λ, h0, hΛ, hfree⟩ := exists_isDyckChain_forall_isLevelChord (h := q.height) (d := 2 * n)
    (hξ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 S.obj))
      (p : 𝕎 S.obj)) (Λ₀ := standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2))
    (by simpa using infinite_setOf_hasRelativePosition_single 1) (by simp [← hq])
  refine ⟨Λ, mem_wittDyckChains_of_isDyckChain h0 hΛ, fun q' hq' hΛ' ↦ ?_⟩
  -- All equations of the chain come from chords of `q`, so the chords of `q'` are chords of `q`.
  refine (DyckWord.eq_of_isLevelChord_imp hq hq' fun i j hj hij ↦ ?_).symm
  have hh : IsDyckHeight q'.height (2 * n) := by simp [← hq']
  let i' : Fin (2 * n + 1) := ⟨i, Nat.lt_succ_of_le (hij.le.trans hj)⟩
  let j' : Fin (2 * n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact hfree i' j' hij.le (even_sub_of_forall_step hij.eq fun l hl ↦ hh.step l (hl.2.trans_le hj))
    ((mem_wittDyckChains.1 hΛ').2.2 i' j' hij)

/-- Let `T` be a set of Dyck words of semilength `n`. Over an infinite perfect algebra, the Dyck
chains for a Dyck word `q` of semilength `n` are covered by those for the words in `T` only if `q`
is in `T`. For `T = {q'}` this says that each Dyck chain for `q` is one for `q'` only if
`q = q'`. -/
theorem wittDyckChains_height_obj_subset_biUnion_iff {T : Set DyckWord} (hq : q.semilength = n)
    (hT : ∀ q' ∈ T, q'.semilength = n) :
    (wittDyckChains p k q.height (2 * n)).obj S ⊆
      ⋃ q' ∈ T, (wittDyckChains p k q'.height (2 * n)).obj S ↔ q ∈ T := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Set.subset_biUnion_of_mem
    (u := fun q' : DyckWord ↦ (wittDyckChains p k q'.height (2 * n)).obj S) h⟩
  obtain ⟨Λ, hΛ, H⟩ := exists_mem_wittDyckChains_height_forall_eq (S := S) hq
  obtain ⟨q', hq', hΛ'⟩ := Set.mem_iUnion₂.1 (hle hΛ)
  exact H q' (hT q' hq') hΛ' ▸ hq'

end Infinite

/-- **The loci of two different Dyck words of the same semilength `n` are not contained in each
other**, if `p` is not a unit in `k`. If it is one, the loci have no points over nonzero rings. -/
theorem wittDyckChains_height_le_height_iff (hp : ¬ IsUnit (p : k)) {q q' : DyckWord}
    (hq : q.semilength = n) (hq' : q'.semilength = n) : wittDyckChains.{u} p k q.height (2 * n) ≤
      wittDyckChains p k q'.height (2 * n) ↔ q = q' := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  -- Compare the points over an algebraic closure of a residue field of characteristic `p`.
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (k ⧸ m)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap (k ⧸ m) K), ← map_natCast (Ideal.Quotient.mk m),
      Ideal.Quotient.eq_zero_iff_mem.2 hpm, map_zero])
  have hK : CommAlgCat.isPerfectFpAlgebra p (.of k K) :=
    CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero K p⟩
  let S : PerfectFpAlgCat.{u} p k := ⟨.of k K, hK⟩
  have : Infinite S.obj := inferInstanceAs (Infinite K)
  exact (wittDyckChains_height_obj_subset_biUnion_iff (S := S) (T := {q'}) hq
    (by simpa using hq')).1 (by simpa only [Set.biUnion_singleton] using hle _)

variable (n) in
/-- If `p` is not a unit in `k`, there are `catalan n` different loci of Dyck chains for the Dyck
words of semilength `n`. By `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber_obj_eq_iUnion` their
union is the zero fibre on points over perfect domains. -/
theorem card_range_wittDyckChains_height (hp : ¬ IsUnit (p : k)) :
    Nat.card (Set.range fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n)) = catalan n := by
  have hinj : Function.Injective fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n) := fun q q' h ↦
    Subtype.ext ((wittDyckChains_height_le_height_iff hp q.property q'.property).1 h.le)
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end TauCeti.AffineGrassmannian
