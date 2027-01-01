/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Solvability along Lie homomorphisms, the radical of a quotient, and ideals inside an ideal

Mathlib transports solvability of a Lie algebra along injective and surjective homomorphisms and
shows that a sum of two solvable ideals is solvable, but it does not record the third and most
frequently used closure property: solvability is an *extension* property.  A Lie algebra with a
solvable ideal whose quotient is solvable is itself solvable.  This file proves that, in the
sharper form that an ideal is solvable as soon as its image under some homomorphism is solvable
and the part of it inside the kernel is, and draws the consequence that the solvable radical is
carried onto the solvable radical by a surjective homomorphism with solvable kernel.

A last section changes direction and looks inside an ideal rather than along a homomorphism. An
ideal `J` of `L` contained in an ideal `I` is also an ideal of the Lie algebra `↥I`, namely
`LieIdeal.restrict I J`, the preimage of `J` under the inclusion `I ↪ L`; the two readings have
the same elements, so `J` is trivial exactly when its reading inside `I` is, and it is solvable
exactly when that reading is. Consequently a solvable ideal of `L` lying inside an ideal with
trivial radical is trivial (`LieIdeal.eq_bot_of_le_of_isSolvable`), which is how a semisimplicity
hypothesis on one ideal constrains the radical of the whole algebra.

The headline corollary is that the quotient of a Noetherian Lie algebra by its radical has
trivial radical, so that the radical is the unique solvable ideal with that property.  In
characteristic zero, where `LieAlgebra.HasTrivialRadical` is Cartan's criterion for
semisimplicity, this is the statement that `L ⧸ radical R L` is semisimple: the first step of the
structure theory, and the missing input for identifying the radical of a scalar extension of `L`
with the scalar extension of its radical.

Everything is phrased through `LieAlgebra.derivedSeriesOfIdeal`, the derived series of an ideal
computed inside the ambient algebra, because the type `↥I` makes images and preimages awkward.
Mathlib already relates the two readings through `LieIdeal.derivedSeries_eq_bot_iff`, and the
two new transport lemmas below are the exact analogues for a general starting ideal of Mathlib's
`LieIdeal.derivedSeries_map_le` and `LieIdeal.derivedSeries_map_eq`, which treat the case of the
whole algebra.

## Main statements

* `LieIdeal.derivedSeriesOfIdeal_map_le` and `LieIdeal.derivedSeriesOfIdeal_map_eq`: the derived
  series of an ideal maps into, and for a surjective homomorphism onto, the derived series of the
  image.
* `LieIdeal.isSolvable_map`: the image of a solvable ideal under a surjective homomorphism is
  solvable.
* `LieIdeal.isSolvable_of_isSolvable_map`: solvability descends from the image together with the
  part of the ideal lying in the kernel.
* `LieHom.map_mem_derivedSeries`: a Lie homomorphism maps the derived series of its source into
  that of its target.
* `LieAlgebra.lie_mem_derivedSeries_one`: every bracket lies in the derived ideal.
* `LieAlgebra.derivedSeries_one_le_ker`: a linear map vanishing on every bracket vanishes on the
  derived ideal.
* `LieAlgebra.lie_mem_of_mem_derivedSeries_succ`: the `(j + 1)`-st term of the derived series maps a
  submodule `W` into `W'` if the brackets of elements of the `j`-th term do.
* `LieAlgebra.derivedAbelianOfIdeal_le`: Mathlib's abelian ideal `LieAlgebra.derivedAbelianOfIdeal`
  of an ideal (the last nonzero term of its derived series when the ideal is solvable, and `⊥`
  otherwise) lies inside the ideal.
* `LieAlgebra.isSolvable_of_isSolvable_ker` and
  `LieAlgebra.isSolvable_iff_ideal_quotient`: solvability is an extension property.
* `LieIdeal.radical_map_eq`: a surjective homomorphism with solvable kernel carries the radical
  onto the radical.
* `LieIdeal.restrict`: an ideal of `L` read as an ideal of an ideal `I` of `L`, with
  `LieIdeal.restrict_eq_bot_iff` and `LieIdeal.isSolvable_restrict_iff` saying that for `J ≤ I`
  the two readings are trivial, respectively solvable, together, and
  `LieIdeal.eq_bot_of_le_of_isSolvable`: **a solvable ideal inside an ideal with trivial radical
  is trivial**.
* `LieAlgebra.hasTrivialRadical_of_equiv` and `LieAlgebra.hasCentralRadical_of_equiv`: triviality
  of the radical, and its equality with the centre, transfer along an isomorphism of Lie algebras.
* `LieAlgebra.hasTrivialRadical_quotient_radical`: **the quotient of a Noetherian Lie algebra by
  its radical has trivial radical**, with `LieAlgebra.radical_le_of_hasTrivialRadical_quotient`
  and `LieAlgebra.hasTrivialRadical_quotient_iff`: the radical is the smallest ideal, and the
  only solvable one, whose quotient has trivial radical.
* `LieEquiv.apply_mem_derivedSeries_iff`, `LieEquiv.derivedSeriesCongr`,
  `LieEquiv.coe_derivedSeriesCongr`, `LieEquiv.derivedSeriesCongr_symm`,
  `LieEquiv.involutive_derivedSeriesCongr`: a Lie equivalence transports membership in every term
  of the derived series and induces an equivalence on each term.

## References

* [N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1-3*][bourbaki1975], Chapter I, §5.
* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter III.
-/

public section

open LieAlgebra

namespace LieIdeal

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
variable (f : L →ₗ⁅R⁆ L') (I : LieIdeal R L)

/-- The image of the `k`-th term of the derived series of an ideal is contained in the `k`-th term
of the derived series of the image.

This is `LieIdeal.derivedSeries_map_le` with `⊤` replaced by an arbitrary ideal. -/
theorem derivedSeriesOfIdeal_map_le (k : ℕ) :
    (derivedSeriesOfIdeal R L k I).map f ≤ derivedSeriesOfIdeal R L' k (I.map f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ]
    exact (map_bracket_le f).trans (LieSubmodule.mono_lie ih ih)

/-- A surjective Lie homomorphism carries the derived series of an ideal onto the derived series
of the image.

This is `LieIdeal.derivedSeries_map_eq` with `⊤` replaced by an arbitrary ideal. -/
theorem derivedSeriesOfIdeal_map_eq (h : Function.Surjective f) (k : ℕ) :
    (derivedSeriesOfIdeal R L k I).map f = derivedSeriesOfIdeal R L' k (I.map f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, map_bracket_eq f h, ih]

/-- The image of a solvable ideal under a surjective Lie homomorphism is solvable. -/
theorem isSolvable_map (h : Function.Surjective f) [IsSolvable ↥I] : IsSolvable ↥(I.map f) := by
  obtain ⟨k, hk⟩ := IsSolvable.solvable (R := R) (L := ↥I)
  rw [derivedSeries_eq_bot_iff] at hk
  refine IsSolvable.mk (R := R) (k := k) ?_
  rw [derivedSeries_eq_bot_iff, ← derivedSeriesOfIdeal_map_eq f I h, map_eq_bot_iff, hk]
  exact bot_le

/-- **Solvability descends along a Lie homomorphism.** An ideal is solvable as soon as its image
is solvable and the part of it lying in the kernel is.

Taking `f` to be the quotient map by a solvable ideal and `I` to be `⊤` recovers the statement
that an extension of a solvable Lie algebra by a solvable ideal is solvable, which is
`LieAlgebra.isSolvable_of_isSolvable_ker` below. -/
theorem isSolvable_of_isSolvable_map (h₁ : IsSolvable ↥(I ⊓ f.ker))
    (h₂ : IsSolvable ↥(I.map f)) : IsSolvable ↥I := by
  obtain ⟨k, hk⟩ := IsSolvable.solvable (R := R) (L := ↥(I.map f))
  obtain ⟨l, hl⟩ := IsSolvable.solvable (R := R) (L := ↥(I ⊓ f.ker))
  rw [derivedSeries_eq_bot_iff] at hk hl
  -- After `k` steps the derived series of `I` has died in the image, so it lies in the kernel.
  have hle : derivedSeriesOfIdeal R L k I ≤ I ⊓ f.ker :=
    le_inf (derivedSeriesOfIdeal_le_self I k)
      (map_eq_bot_iff.mp (le_bot_iff.mp ((derivedSeriesOfIdeal_map_le f I k).trans hk.le)))
  refine IsSolvable.mk (R := R) (k := l + k) ?_
  rw [derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add]
  exact le_bot_iff.mp ((derivedSeriesOfIdeal_mono hle l).trans hl.le)

variable {f} in
/-- A surjective Lie homomorphism maps the radical into the target radical. -/
theorem map_radical_le_of_surjective (hf : Function.Surjective f) :
    (radical R L).map f ≤ radical R L' := by
  rw [LieIdeal.map_le_iff_le_comap]
  refine sSup_le fun I hI ↦ ?_
  have : IsSolvable ↥I := hI
  exact (LieIdeal.map_le_iff_le_comap).mp (le_sSup (isSolvable_map f I hf))

variable {f} in
/-- A surjective Lie homomorphism preserves the bracket with the solvable radical. -/
theorem map_lie_radical_le_of_surjective (hf : Function.Surjective f) :
    LieIdeal.map f ⁅(⊤ : LieIdeal R L), radical R L⁆ ≤ ⁅(⊤ : LieIdeal R L'), radical R L'⁆ :=
  (LieIdeal.map_bracket_le f).trans
    (LieSubmodule.mono_lie le_top (map_radical_le_of_surjective hf))

/-- A surjective Lie homomorphism with solvable kernel carries the solvable radical onto the
solvable radical. -/
theorem radical_map_eq (h : Function.Surjective f)
    (hker : IsSolvable ↥f.ker) : (radical R L).map f = radical R L' := by
  have hmap : ∀ J : LieIdeal R L', (J.comap f).map f = J := fun J => by
    rw [map_comap_eq (f.isIdealMorphism_of_surjective h),
      f.idealRange_eq_top_of_surjective h, top_inf_eq]
  refine le_antisymm (map_radical_le_of_surjective h) (sSup_le fun J hJ ↦ ?_)
  have hJ' : IsSolvable ↥J := hJ
  have hcomap : IsSolvable ↥(J.comap f) :=
    isSolvable_of_isSolvable_map f _ (le_solvable_ideal_solvable inf_le_right hker)
      (by rw [hmap]; exact hJ')
  calc J = (J.comap f).map f := (hmap J).symm
    _ ≤ (radical R L).map f := map_mono (le_sSup hcomap)

/-! ### Ideals inside an ideal -/

section Restrict

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **An ideal of `L`, read inside an ideal `I` of `L`**: the preimage of `J` under the inclusion
`I ↪ L`.  For `J ≤ I` this presents `J` itself as an ideal of the Lie algebra `↥I`, which is what
lets the ideal theory of `↥I` speak about ideals of `L` that happen to lie in `I`. -/
def restrict (I J : LieIdeal R L) : LieIdeal R I :=
  LieIdeal.comap I.incl J

@[simp]
theorem mem_restrict {I J : LieIdeal R L} {x : I} : x ∈ I.restrict J ↔ (x : L) ∈ J :=
  Iff.rfl

/-- The inclusion of `I.restrict J` into `J`: both are the elements of `L` lying in `I` and in
`J`, presented inside `↥I` and inside `L` respectively. -/
private def restrictIncl (I J : LieIdeal R L) : ↥(I.restrict J) →ₗ⁅R⁆ ↥J :=
  I.incl.lieIdealComap J

private theorem restrictIncl_injective (I J : LieIdeal R L) :
    Function.Injective (restrictIncl I J) :=
  I.incl.lieIdealComap_injective J I.incl_injective

private theorem restrictIncl_surjective {I J : LieIdeal R L} (h : J ≤ I) :
    Function.Surjective (restrictIncl I J) :=
  fun x => ⟨⟨⟨(x : L), h x.property⟩, x.property⟩, Subtype.ext (I.incl.coe_lieIdealComap_apply J _)⟩

/-- Read inside an ideal, a solvable ideal stays solvable. -/
instance isSolvable_restrict (I J : LieIdeal R L) [IsSolvable ↥J] :
    IsSolvable ↥(I.restrict J) :=
  (restrictIncl_injective I J).lieAlgebra_isSolvable

/-- An ideal contained in `I` is solvable exactly when it is solvable read inside `I`. -/
theorem isSolvable_restrict_iff {I J : LieIdeal R L} (h : J ≤ I) :
    IsSolvable ↥(I.restrict J) ↔ IsSolvable ↥J :=
  ⟨fun _ => (restrictIncl_surjective h).lieAlgebra_isSolvable, fun _ => isSolvable_restrict I J⟩

/-- An ideal contained in `I` is trivial exactly when it is trivial read inside `I`. -/
theorem restrict_eq_bot_iff {I J : LieIdeal R L} (h : J ≤ I) : I.restrict J = ⊥ ↔ J = ⊥ := by
  constructor
  · refine fun hJ => le_bot_iff.mp fun x hx => ?_
    have hx' : (⟨x, h hx⟩ : I) ∈ I.restrict J := hx
    rw [hJ, LieSubmodule.mem_bot] at hx'
    rw [LieSubmodule.mem_bot]
    exact congrArg (fun z : I => (z : L)) hx'
  · rintro rfl
    refine le_bot_iff.mp fun x hx => ?_
    have hx' : (x : L) ∈ (⊥ : LieIdeal R L) := mem_restrict.mp hx
    rw [LieSubmodule.mem_bot] at hx' ⊢
    exact Subtype.ext hx'

/-- **A solvable ideal contained in an ideal with trivial radical is trivial.**  The ideals of `L`
lying inside `I` are ideals of `↥I`, and `LieAlgebra.HasTrivialRadical` kills the solvable ones. -/
theorem eq_bot_of_le_of_isSolvable {I J : LieIdeal R L} [HasTrivialRadical R I] (h : J ≤ I)
    [IsSolvable ↥J] : J = ⊥ :=
  (restrict_eq_bot_iff h).mp (HasTrivialRadical.eq_bot_of_isSolvable _)

end Restrict

end LieIdeal

namespace LieHom

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie homomorphism maps each term of the derived series of `L` into the corresponding term of
the derived series of `L'`: the elementwise form of `LieIdeal.derivedSeries_map_le`. -/
theorem map_mem_derivedSeries (f : L →ₗ⁅R⁆ L') (k : ℕ) {x : L} (hx : x ∈ derivedSeries R L k) :
    f x ∈ derivedSeries R L' k :=
  LieIdeal.derivedSeries_map_le (f := f) k (LieIdeal.mem_map hx)

end LieHom

namespace LieAlgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- Every bracket lies in the derived ideal `⁅L, L⁆`, the first term of the derived series. -/
theorem lie_mem_derivedSeries_one (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- A linear map vanishing on every bracket `⁅x, y⁆` vanishes on the derived ideal `⁅L, L⁆`, which
these brackets span. -/
theorem derivedSeries_one_le_ker {M : Type*} [AddCommGroup M] [Module R M] (f : L →ₗ[R] M)
    (h : ∀ x y : L, f ⁅x, y⁆ = 0) : (derivedSeries R L 1).toSubmodule ≤ LinearMap.ker f := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact h x y

/-- The `(j + 1)`-st term of the derived series is spanned by the brackets of elements of the `j`-th
term, so it maps `W` into `W'` if these brackets do. -/
theorem lie_mem_of_mem_derivedSeries_succ {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] {j : ℕ} {W W' : Submodule R M}
    (h : ∀ a ∈ derivedSeries R L j, ∀ b ∈ derivedSeries R L j, ∀ w ∈ W, ⁅⁅a, b⁆, w⁆ ∈ W') :
    ∀ x ∈ derivedSeries R L (j + 1), ∀ w ∈ W, ⁅x, w⁆ ∈ W' := by
  intro x hx w hw
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, b, hb, rfl⟩ := hx; exact h a ha b hb w hw
  | zero => rw [zero_lie]; exact zero_mem W'
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

/-- The ideal `derivedAbelianOfIdeal I` is contained in `I`. When `I` is solvable this is the last
nonzero term of its derived series; otherwise it is `⊥`. -/
theorem derivedAbelianOfIdeal_le (I : LieIdeal R L) : derivedAbelianOfIdeal I ≤ I := by
  rw [derivedAbelianOfIdeal]
  split
  · exact bot_le
  · exact derivedSeriesOfIdeal_le_self I _

/-- **An extension of a solvable Lie algebra by a solvable ideal is solvable.** The homomorphism
need not be surjective: it suffices that its kernel and its target are solvable. -/
theorem isSolvable_of_isSolvable_ker {f : L →ₗ⁅R⁆ L'} (h₁ : IsSolvable ↥f.ker)
    (h₂ : IsSolvable L') : IsSolvable L := by
  have h₃ : IsSolvable ↥(⊤ : LieIdeal R L) :=
    LieIdeal.isSolvable_of_isSolvable_map f ⊤ (le_solvable_ideal_solvable inf_le_right h₁)
      inferInstance
  exact (solvable_iff_equiv_solvable LieIdeal.topEquiv).mp h₃

/-- **Solvability is an extension property**: a Lie algebra is solvable exactly when both an ideal
and the quotient by it are. -/
theorem isSolvable_iff_ideal_quotient (I : LieIdeal R L) :
    IsSolvable L ↔ IsSolvable ↥I ∧ IsSolvable (L ⧸ I) := by
  refine ⟨fun _ => ⟨inferInstance, I.surjective_mkQ.lieAlgebra_isSolvable⟩, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := h
  exact isSolvable_of_isSolvable_ker (f := I.mkQ) (by rwa [I.mkQ_ker]) h₂

/-- **Triviality of the radical transfers along an isomorphism of Lie algebras.**

No finiteness hypothesis is needed: neither Lie algebra has to be Noetherian or
finite-dimensional. -/
theorem hasTrivialRadical_of_equiv [HasTrivialRadical R L] (e : L ≃ₗ⁅R⁆ L') :
    HasTrivialRadical R L' :=
  hasTrivialRadical_of_no_solvable_ideals fun I hI => by
    have hbot : I.map (e.symm : L' →ₗ⁅R⁆ L) = ⊥ :=
      HasTrivialRadical.eq_bot_of_isSolvable
        (hI := LieIdeal.isSolvable_map _ _ e.symm.surjective) _
    have hker : (e.symm : L' →ₗ⁅R⁆ L).ker = ⊥ := (LieHom.ker_eq_bot _).mpr e.symm.injective
    rw [LieIdeal.map_eq_bot_iff, hker, le_bot_iff] at hbot
    exact hbot

/-- **Reductivity transfers along an isomorphism of Lie algebras**: if the radical of `L` is its
centre, then so is the radical of `L'`.

No finiteness hypothesis is needed: neither Lie algebra has to be Noetherian or
finite-dimensional. -/
theorem hasCentralRadical_of_equiv [HasCentralRadical R L] (e : L ≃ₗ⁅R⁆ L') :
    HasCentralRadical R L' :=
  hasCentralRadical_of_radical_le R L' fun x hx => by
    have hker : IsSolvable ↥(e.symm : L' →ₗ⁅R⁆ L).ker := by
      rw [(LieHom.ker_eq_bot _).mpr e.symm.injective]
      infer_instance
    -- the inverse isomorphism carries the radical of `L'` onto the radical of `L`, its centre
    have hx' : e.symm x ∈ center R L := by
      rw [← radical_eq_center, ← LieIdeal.radical_map_eq _ e.symm.surjective hker]
      exact LieIdeal.mem_map hx
    rw [LieModule.mem_maxTrivSubmodule] at hx' ⊢
    intro y
    have h := congrArg e (hx' (e.symm y))
    rwa [LieEquiv.map_lie, e.apply_symm_apply, e.apply_symm_apply, map_zero] at h

variable (R L)

/-- **The quotient of a Noetherian Lie algebra by its solvable radical has trivial radical.**

Over a field of characteristic zero, where `LieAlgebra.HasTrivialRadical` is equivalent to
semisimplicity by Cartan's criterion, this says that `L ⧸ radical R L` is semisimple. -/
instance hasTrivialRadical_quotient_radical [IsNoetherian R L] :
    HasTrivialRadical R (L ⧸ radical R L) where
  radical_eq_bot := by
    rw [← LieIdeal.radical_map_eq (radical R L).mkQ (radical R L).surjective_mkQ
        (by rw [LieIdeal.mkQ_ker]; infer_instance),
      LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]

variable {R L}

/-- **The radical is contained in every ideal whose quotient has trivial radical.** Every ideal
`I` whose quotient `L ⧸ I` has trivial radical contains the radical of `L`; combined with
`hasTrivialRadical_quotient_radical`, the radical is the smallest such ideal when `L` is
Noetherian. -/
theorem radical_le_of_hasTrivialRadical_quotient (I : LieIdeal R L)
    [HasTrivialRadical R (L ⧸ I)] : radical R L ≤ I :=
  sSup_le fun J (hJ : IsSolvable J) => by
    have hbot : J.map I.mkQ = ⊥ :=
      HasTrivialRadical.eq_bot_of_isSolvable
        (hI := LieIdeal.isSolvable_map I.mkQ J I.surjective_mkQ) _
    rwa [LieIdeal.map_eq_bot_iff, I.mkQ_ker] at hbot

/-- **The radical is the unique solvable ideal whose quotient has trivial radical.** -/
@[simp]
theorem hasTrivialRadical_quotient_iff [IsNoetherian R L] (I : LieIdeal R L) [IsSolvable ↥I] :
    HasTrivialRadical R (L ⧸ I) ↔ I = radical R L :=
  ⟨fun _ => le_antisymm ((LieIdeal.solvable_iff_le_radical R L I).mp ‹_›)
      (radical_le_of_hasTrivialRadical_quotient I),
    fun h => h ▸ hasTrivialRadical_quotient_radical R L⟩

end LieAlgebra

namespace LieEquiv

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie equivalence preserves membership in every term of the derived series. -/
@[simp]
theorem apply_mem_derivedSeries_iff (e : L ≃ₗ⁅R⁆ L') (k : ℕ) {x : L} :
    e x ∈ derivedSeries R L' k ↔ x ∈ derivedSeries R L k := by
  rw [← LieIdeal.derivedSeries_map_eq k e.surjective, LieIdeal.mem_map_equiv]
  simp

/-- The Lie equivalence on the `k`-th term of the derived series induced by a Lie equivalence. -/
def derivedSeriesCongr (e : L ≃ₗ⁅R⁆ L') (k : ℕ) :
    derivedSeries R L k ≃ₗ⁅R⁆ derivedSeries R L' k :=
  e.ofSubalgebras (derivedSeries R L k).toLieSubalgebra (derivedSeries R L' k).toLieSubalgebra <|
    LieSubalgebra.map_eq_of_mem e
      (fun _ hx ↦ (e.apply_mem_derivedSeries_iff k).mpr hx)
      (fun y hy ↦ (e.apply_mem_derivedSeries_iff k).mp (by simpa using hy))

/-- `derivedSeriesCongr` agrees with `e` on underlying elements. -/
@[simp]
theorem coe_derivedSeriesCongr (e : L ≃ₗ⁅R⁆ L') (k : ℕ) (x : derivedSeries R L k) :
    (e.derivedSeriesCongr k x : L') = e x :=
  e.ofSubalgebras_apply (derivedSeries R L k).toLieSubalgebra
    (derivedSeries R L' k).toLieSubalgebra _ x

/-- `derivedSeriesCongr` commutes with `.symm`. -/
@[simp]
theorem derivedSeriesCongr_symm (e : L ≃ₗ⁅R⁆ L') (k : ℕ) :
    (e.derivedSeriesCongr k).symm = e.symm.derivedSeriesCongr k :=
  e.ofSubalgebras_symm _

/-- `derivedSeriesCongr` preserves involutivity. -/
theorem involutive_derivedSeriesCongr {θ : L ≃ₗ⁅R⁆ L} (hθ : Function.Involutive θ) (k : ℕ) :
    Function.Involutive (θ.derivedSeriesCongr k) :=
  fun x ↦ Subtype.ext (hθ x)

/-- Equivalence between `derivedSeries R L k` and `L` when `derivedSeries R L k = ⊤`. -/
def derivedSeriesTopEquiv {k : ℕ} (htop : derivedSeries R L k = ⊤) :
    derivedSeries R L k ≃ₗ⁅R⁆ L :=
  (LieEquiv.ofEq (derivedSeries R L k).toLieSubalgebra (⊤ : LieSubalgebra R L)
    (by rw [htop]; rfl)).trans LieSubalgebra.topEquiv

/-- `derivedSeriesTopEquiv` agrees with the coercion to `L`. -/
@[simp]
theorem coe_derivedSeriesTopEquiv {k : ℕ} (htop : derivedSeries R L k = ⊤)
    (x : derivedSeries R L k) :
    derivedSeriesTopEquiv htop x = (x : L) :=
  (LieEquiv.trans_apply _ LieSubalgebra.topEquiv x).trans
    ((LieSubalgebra.topEquiv_apply _).trans
      (LieEquiv.ofEq_apply (derivedSeries R L k).toLieSubalgebra _ _ x))

end LieEquiv
