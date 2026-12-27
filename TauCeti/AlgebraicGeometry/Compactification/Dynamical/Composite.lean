/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Dynamical.Identity
import TauCeti.AlgebraicGeometry.IdealSheaf.Span

/-!
# Composites and iterates of dynamical compactifications

The composite of two correspondences `(p₁, p₂)` from `C` and `(q₁, q₂)` from `C'` on `X` is the
fibre product of `p₂` and `q₁`, with its first projection followed by `p₁` and its second projection
followed by `q₂`. If both have dynamical compactifications with the same space `Xbar` and the same
boundaries, the fibre product of the second projection of the first and the first projection of the
second is a dynamical compactification of the composite, with the same space and boundaries.

This uses the dynamics. Without it, the fibre product of two compactified correspondences need not
compactify the composite, since a point whose two outer projections lie in `X` can have its middle
projection on the boundary of `Xbar`. Here the middle projection of such a point lies on neither
`D⁺`, which the first correspondence expands, nor `D⁻`, which the second contracts, so it lies
in `X`.

The composite of two strict dynamical compactifications is strict, and the exponents of the
ideal-power inequalities multiply. The composite is compact as soon as one of the two is. The
iterates of a dynamical compactification, starting from the identity correspondence of `X`, are
dynamical compactifications with the same space and boundaries, and those for `n ≠ 0` are strict or
compact if the given one is. The iterate for `n + 1` is the fibre product of the iterate for `n`
with the given one, which is isomorphic to their composite.

## Main definitions

* `TauCeti.DynamicalCompactification.composite`: the composite of two dynamical compactifications.
  The boundaries of the second may be given on another compactification of `X`, as pullbacks of
  those of the first.
* `TauCeti.DynamicalCompactification.iterate`: the iterates of a dynamical compactification.
* `TauCeti.DynamicalCompactification.iterateSuccIso`: the iterate for `n + 1` is isomorphic to the
  composite of the iterate for `n` with the given one, as a span over the compactified space.

## Main results

* `TauCeti.DynamicalCompactification.IsStrictDynamical.composite`,
  `TauCeti.DynamicalCompactification.IsStrictDynamical.iterate`: composites and iterates of strict
  dynamical compactifications are strict.
* `TauCeti.DynamicalCompactification.IsCompactDynamical.composite_left`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.composite_right`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.iterate`: a composite with a compact factor
  is compact, and so are the iterates of a compact dynamical compactification.
* `TauCeti.DynamicalCompactification.composite_positive_pow_le`,
  `TauCeti.DynamicalCompactification.composite_negative_pow_le`: the ideal-power inequalities for a
  composite, with the products of the exponents.
* `TauCeti.DynamicalCompactification.iterate_positive_pow_le`,
  `TauCeti.DynamicalCompactification.iterate_negative_pow_le`: the ideal-power inequalities for the
  `n`-th iterate, with the `n`-th powers of the exponents.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §2.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.DynamicalCompactification

variable {C C' X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}
  {q₁ q₂ : C' ⟶ X} {hq : q₁ ≫ f = q₂ ≫ f}

/-- The interior of a composite is the locus where its two outer projections lie in `X`. The middle
projection of such a point lies in `X` as well: it is off the positive boundary, which is expanded
by the first factor, and off the negative boundary, which is contracted by the second. -/
private theorem opensRange_pullback_map (A : DynamicalCompactification p₁ p₂ hp)
    {U V E E' : Scheme.{u}} {r : E ⟶ X} {s : E' ⟶ X}
    {a₁ a₂ : U ⟶ A.space.Xbar} {b₁ b₂ : V ⟶ A.space.Xbar} {i : E ⟶ U} {i' : E' ⟶ V}
    [IsOpenImmersion i] [IsOpenImmersion i'] (e₁ : r ≫ A.space.j = i ≫ a₂)
    (e₂ : s ≫ A.space.j = i' ≫ b₁)
    (hi : i.opensRange = a₁ ⁻¹ᵁ A.space.j.opensRange ⊓ a₂ ⁻¹ᵁ A.space.j.opensRange)
    (hi' : i'.opensRange = b₁ ⁻¹ᵁ A.space.j.opensRange ⊓ b₂ ⁻¹ᵁ A.space.j.opensRange)
    (ha : (A.positive.comap a₂).support ≤ (A.positive.comap a₁).support)
    (hb : (A.negative.comap b₁).support ≤ (A.negative.comap b₂).support) :
    (pullback.map r s a₂ b₁ i i' A.space.j e₁ e₂).opensRange =
      (pullback.fst a₂ b₁ ≫ a₁) ⁻¹ᵁ A.space.j.opensRange ⊓
        (pullback.snd a₂ b₁ ≫ b₂) ⁻¹ᵁ A.space.j.opensRange := by
  have hmap : (pullback.map r s a₂ b₁ i i' A.space.j e₁ e₂).opensRange =
      pullback.fst a₂ b₁ ⁻¹ᵁ i.opensRange ⊓ pullback.snd a₂ b₁ ⁻¹ᵁ i'.opensRange :=
    TopologicalSpace.Opens.ext (Scheme.Pullback.range_map r s a₂ b₁ i i' A.space.j e₁ e₂)
  have hmid : (pullback.fst a₂ b₁ ≫ a₁) ⁻¹ᵁ A.space.j.opensRange ⊓
      (pullback.snd a₂ b₁ ≫ b₂) ⁻¹ᵁ A.space.j.opensRange ≤
        (pullback.fst a₂ b₁ ≫ a₂) ⁻¹ᵁ A.space.j.opensRange := by
    rw [support_comap, support_comap] at ha hb
    intro z hz
    simp only [TopologicalSpace.Opens.mem_inf, Scheme.Hom.mem_preimage,
      mem_opensRange_space_j_iff] at hz ⊢
    refine ⟨fun h ↦ hz.1.1 (ha h), fun h ↦ hz.2.2 ?_⟩
    rw [pullback.condition] at h
    exact hb h
  simp only [hmap, hi, hi', Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
    ← pullback.condition]
  exact le_antisymm (inf_le_inf inf_le_left inf_le_right)
    (le_inf (le_inf inf_le_left hmid) (le_inf hmid inf_le_right))

section Composite

variable (A : DynamicalCompactification p₁ p₂ hp) (B : DynamicalCompactification q₁ q₂ hq)
  (g : B.space ⟶ A.space) (hpos : A.positive.comap g.hom.h = B.positive)
  (hneg : A.negative.comap g.hom.h = B.negative)

include hpos hneg in
/-- A map between the spaces of two dynamical compactifications is strict if the boundaries of its
source are the pullbacks of those of its target. -/
theorem strict_of_comap_eq : Compactification.strict f g := by
  rw [Compactification.strict_iff, ← A.boundary, ← B.boundary, ← hpos, ← hneg, ← comap_mul,
    compl_support_comap]

/-- The composite of two dynamical compactifications. Let `A` and `B` compactify correspondences
`(p₁, p₂)` and `(q₁, q₂)` on `X`, and let `g` be a map from the space of `B` to that of `A` along
which the boundaries of `A` pull back to those of `B`, for instance the identity if both have the
same space and boundaries. The composite has the space and the boundaries of `A`, its ambient scheme
is the fibre product of the second projection of `A` and the first projection of `B` followed by
`g`, and it compactifies the composite correspondence on the fibre product of `p₂` and `q₁`.

The same construction for compactified correspondences without dynamics fails, since a point whose
two outer projections lie in `X` can have its middle projection on the boundary. Here the middle
projection lies in `X`, because `A` expands the positive and `B` contracts the negative boundary. -/
-- The space and the ambient scheme must compute in the types of the projections.
@[expose, implicit_reducible]
noncomputable def composite :
    DynamicalCompactification (f := f) (pullback.fst p₂ q₁ ≫ p₁) (pullback.snd p₂ q₁ ≫ q₂)
      (by rw [Category.assoc, hp, pullback.condition_assoc, hq, Category.assoc]) where
  toCorrespondenceCompactification :=
    .ofProjections A.space (a₁ := pullback.fst A.snd (B.fst ≫ g.hom.h) ≫ A.fst)
      (a₂ := pullback.snd A.snd (B.fst ≫ g.hom.h) ≫ B.snd ≫ g.hom.h)
      (by simp only [Category.assoc, ← A.snd_p, pullback.condition_assoc, g.hom.h_π, B.snd_p])
      (i := pullback.map p₂ q₁ A.snd (B.fst ≫ g.hom.h) A.j B.j A.space.j A.j_snd.symm (by simp))
      (by simp) (by simp)
      (by
        refine A.opensRange_pullback_map _ _ A.opensRange_j ?_ A.expanded ?_
        · rw [B.opensRange_j, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
            (Compactification.strict_iff g).mp (A.strict_of_comap_eq B g hpos hneg)]
        · rw [comap_comp, comap_comp, hneg]
          exact B.contracted)
  positive := A.positive
  negative := A.negative
  boundary := A.boundary
  expanded := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]
    refine support_comap_comp_le pullback.condition A.expanded ?_
    rw [comap_comp, comap_comp, hpos]
    exact B.expanded
  contracted := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]
    refine support_comap_comp_le pullback.condition.symm ?_ A.contracted
    rw [comap_comp, comap_comp, hneg]
    exact B.contracted

@[simp]
theorem composite_space : (A.composite B g hpos hneg).space = A.space :=
  rfl

@[simp]
theorem composite_ambient :
    (A.composite B g hpos hneg).ambient = pullback A.snd (B.fst ≫ g.hom.h) :=
  rfl

@[simp]
theorem composite_j : (A.composite B g hpos hneg).j =
    pullback.map p₂ q₁ A.snd (B.fst ≫ g.hom.h) A.j B.j A.space.j A.j_snd.symm (by simp) :=
  rfl

@[simp]
theorem composite_fst :
    (A.composite B g hpos hneg).fst = pullback.fst A.snd (B.fst ≫ g.hom.h) ≫ A.fst := by
  simp only [composite, CorrespondenceCompactification.ofProjections_fst]

@[simp]
theorem composite_snd : (A.composite B g hpos hneg).snd =
    pullback.snd A.snd (B.fst ≫ g.hom.h) ≫ B.snd ≫ g.hom.h := by
  simp only [composite, CorrespondenceCompactification.ofProjections_snd]

@[simp]
theorem composite_positive : (A.composite B g hpos hneg).positive = A.positive :=
  rfl

@[simp]
theorem composite_negative : (A.composite B g hpos hneg).negative = A.negative :=
  rfl

variable {A B}

/-- If `(p₁*I⁺) ^ a ≤ (p₂*I⁺) ^ b` for the first of two dynamical compactifications and
`(q₁*I⁺) ^ a' ≤ (q₂*I⁺) ^ b'` for the second, the composite satisfies the same inequality with the
exponents `a * a'` and `b * b'`. -/
theorem composite_positive_pow_le {a b a' b' : ℕ}
    (hA : A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b)
    (hB : B.positive.comap B.fst ^ a' ≤ B.positive.comap B.snd ^ b') :
    A.positive.comap (A.composite B g hpos hneg).fst ^ (a * a') ≤
      A.positive.comap (A.composite B g hpos hneg).snd ^ (b * b') := by
  rw [composite_fst, composite_snd]
  refine comap_comp_pow_le pullback.condition hA ?_
  rwa [comap_comp, comap_comp, hpos]

/-- If `(p₂*I⁻) ^ a ≤ (p₁*I⁻) ^ b` for the first of two dynamical compactifications and
`(q₂*I⁻) ^ a' ≤ (q₁*I⁻) ^ b'` for the second, the composite satisfies the same inequality with the
exponents `a * a'` and `b * b'`. -/
theorem composite_negative_pow_le {a b a' b' : ℕ}
    (hA : A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b)
    (hB : B.negative.comap B.snd ^ a' ≤ B.negative.comap B.fst ^ b') :
    A.negative.comap (A.composite B g hpos hneg).snd ^ (a * a') ≤
      A.negative.comap (A.composite B g hpos hneg).fst ^ (b * b') := by
  rw [composite_fst, composite_snd, mul_comm a, mul_comm b]
  refine comap_comp_pow_le pullback.condition.symm ?_ hA
  rwa [comap_comp, comap_comp, hneg]

/-- The composite of two strict dynamical compactifications is strict. -/
theorem IsStrictDynamical.composite (hA : A.IsStrictDynamical) (hB : B.IsStrictDynamical) :
    (A.composite B g hpos hneg).IsStrictDynamical := by
  rw [isStrictDynamical_iff] at hA hB ⊢
  obtain ⟨a, b, ha, hab, hA₁, hA₂⟩ := hA
  obtain ⟨a', b', ha', hab', hB₁, hB₂⟩ := hB
  exact ⟨a * a', b * b', Nat.mul_pos ha ha', Nat.mul_lt_mul'' hab hab',
    composite_positive_pow_le g hpos hneg hA₁ hB₁, composite_negative_pow_le g hpos hneg hA₂ hB₂⟩

variable (B) in
/-- The composite of two dynamical compactifications is compact if the first one is. -/
theorem IsCompactDynamical.composite_left (hA : A.IsCompactDynamical) :
    (A.composite B g hpos hneg).IsCompactDynamical := by
  rw [isCompactDynamical_iff] at hA ⊢
  rw [composite_fst, composite_snd, composite_positive, composite_negative]
  refine ⟨support_comap_comp_subset_interior_left pullback.condition hA.1 ?_,
    support_comap_comp_subset_interior_right pullback.condition.symm ?_ hA.2⟩
  · rw [comap_comp, comap_comp, hpos]
    exact B.expanded
  · rw [comap_comp, comap_comp, hneg]
    exact B.contracted

variable (A) in
/-- The composite of two dynamical compactifications is compact if the second one is. -/
theorem IsCompactDynamical.composite_right (hB : B.IsCompactDynamical) :
    (A.composite B g hpos hneg).IsCompactDynamical := by
  rw [isCompactDynamical_iff] at hB ⊢
  rw [composite_fst, composite_snd, composite_positive, composite_negative]
  refine ⟨support_comap_comp_subset_interior_right pullback.condition A.expanded ?_,
    support_comap_comp_subset_interior_left pullback.condition.symm ?_ A.contracted⟩
  · rw [comap_comp, comap_comp, hpos]
    exact hB.1
  · rw [comap_comp, comap_comp, hneg]
    exact hB.2

end Composite

section Iterate

variable (A : DynamicalCompactification p₁ p₂ hp)

/-- The interior of an iterate is the locus where its two outer projections lie in `X`. -/
theorem opensRange_spanHom_iterate (n : ℕ) : (A.spanHom.iterate n).hom.opensRange =
    ((Span.ofLegs A.fst A.snd).iterate n).l ⁻¹ᵁ A.space.j.opensRange ⊓
      ((Span.ofLegs A.fst A.snd).iterate n).r ⁻¹ᵁ A.space.j.opensRange := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- By definition, the inclusion for `n + 1` is the map of fibre products induced by the
    -- inclusion for `n` and that of `A`, and the projections are composites with those for `n`.
    exact A.opensRange_pullback_map (A.spanHom.iterate n).hom_r.symm A.spanHom.hom_l.symm ih
      A.opensRange_j (support_comap_iterate_r_le A.expanded n) A.contracted

/-- The iterates of a dynamical compactification `A`, with the space and the boundaries of `A`. The
correspondence and its compactification are the iterates of the spans `(p₁, p₂)` and
`(A.fst, A.snd)`: the identity correspondence for `n = 0`, and for `n + 1` the fibre product of the
iterate for `n` with `A`, which is isomorphic to the composite of the two. -/
-- The space and the ambient scheme must compute in the types of the projections.
@[expose, implicit_reducible]
noncomputable def iterate (n : ℕ) :
    DynamicalCompactification (f := f) ((Span.ofLegs p₁ p₂).iterate n).l
      ((Span.ofLegs p₁ p₂).iterate n).r ((Span.ofLegs p₁ p₂).iterate_l_comp hp n) where
  toCorrespondenceCompactification :=
    .ofProjections A.space ((Span.ofLegs A.fst A.snd).iterate_l_comp A.snd_p.symm n)
      (A.spanHom.iterate n).hom_l (A.spanHom.iterate n).hom_r (A.opensRange_spanHom_iterate n)
  positive := A.positive
  negative := A.negative
  boundary := A.boundary
  expanded := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]
    exact support_comap_iterate_r_le A.expanded n
  contracted := by
    rw [CorrespondenceCompactification.ofProjections_fst,
      CorrespondenceCompactification.ofProjections_snd]
    exact support_comap_iterate_l_le A.contracted n

/-- The iterate for `n = 0` is the identity correspondence. -/
theorem iterate_zero :
    A.iterate 0 = identity A.space A.positive A.negative A.boundary :=
  rfl

variable (n : ℕ)

@[simp]
theorem iterate_space : (A.iterate n).space = A.space :=
  rfl

@[simp]
theorem iterate_ambient : (A.iterate n).ambient = ((Span.ofLegs A.fst A.snd).iterate n).apex :=
  rfl

@[simp]
theorem iterate_j : (A.iterate n).j = (A.spanHom.iterate n).hom :=
  rfl

@[simp]
theorem iterate_fst : (A.iterate n).fst = ((Span.ofLegs A.fst A.snd).iterate n).l := by
  simp only [iterate, CorrespondenceCompactification.ofProjections_fst]

@[simp]
theorem iterate_snd : (A.iterate n).snd = ((Span.ofLegs A.fst A.snd).iterate n).r := by
  simp only [iterate, CorrespondenceCompactification.ofProjections_snd]

@[simp]
theorem iterate_positive : (A.iterate n).positive = A.positive :=
  rfl

@[simp]
theorem iterate_negative : (A.iterate n).negative = A.negative :=
  rfl

/-- The first projection of the iterate for `n + 1` is the first projection of the fibre product of
the iterate for `n` with `A`. -/
theorem iterate_succ_fst : (A.iterate (n + 1)).fst =
    pullback.fst ((Span.ofLegs A.fst A.snd).iterate n).r A.fst ≫ (A.iterate n).fst := by
  rw [iterate_fst, iterate_fst]
  -- The left leg of the iterated span for `n + 1` is that of the composite span.
  rfl

/-- The second projection of the iterate for `n + 1` is the second projection of the fibre product
of the iterate for `n` with `A`. -/
theorem iterate_succ_snd : (A.iterate (n + 1)).snd =
    pullback.snd ((Span.ofLegs A.fst A.snd).iterate n).r A.fst ≫ A.snd := by
  rw [iterate_snd]
  -- The right leg of the iterated span for `n + 1` is that of the composite span.
  rfl

/-- The inclusion of the iterate for `n + 1` is the map of fibre products induced by the inclusions
of the iterate for `n` and of `A`. -/
theorem iterate_succ_j : (A.iterate (n + 1)).j = pullback.map _ _ _ _ (A.iterate n).j A.j
    A.space.j (A.spanHom.iterate n).hom_r.symm A.j_fst.symm :=
  -- The inclusion of the iterate is the iterate of the inclusion as a map of spans.
  rfl

/-- The ambient schemes of the iterate for `n + 1` and of the composite of the iterate for `n` with
`A`, along the identity of the space, are isomorphic as spans over the compactified space, that is,
over both projections. The isomorphism also commutes with the inclusions of the correspondence
(`j_iterateSuccIso_hom`), and both have the space and the boundaries of `A`, so the iterate for
`n + 1` is this composite up to isomorphism. -/
noncomputable def iterateSuccIso :
    Span.ofLegs (A.iterate (n + 1)).fst (A.iterate (n + 1)).snd ≅
      Span.ofLegs ((A.iterate n).composite A (𝟙 A.space) (by simp) (by simp)).fst
        ((A.iterate n).composite A (𝟙 A.space) (by simp) (by simp)).snd :=
  Span.mkIso (pullback.congrHom (A.iterate_snd n).symm (Category.comp_id A.fst).symm)
    (by rw [Span.ofLegs_l, Span.ofLegs_l, composite_fst, iterate_succ_fst]; simp)
    (by rw [Span.ofLegs_r, Span.ofLegs_r, composite_snd, iterate_succ_snd]; simp)

@[simp]
theorem iterateSuccIso_hom_hom : (A.iterateSuccIso n).hom.hom =
    (pullback.congrHom (A.iterate_snd n).symm (Category.comp_id A.fst).symm).hom :=
  (rfl)

@[simp]
theorem iterateSuccIso_inv_hom : (A.iterateSuccIso n).inv.hom =
    (pullback.congrHom (A.iterate_snd n).symm (Category.comp_id A.fst).symm).inv :=
  (rfl)

/-- The isomorphism between the iterate for `n + 1` and the composite of the iterate for `n` with
`A` commutes with the inclusions of the correspondence. -/
theorem j_iterateSuccIso_hom : (A.iterate (n + 1)).j ≫ (A.iterateSuccIso n).hom.hom =
    ((A.iterate n).composite A (𝟙 A.space) (by simp) (by simp)).j := by
  rw [iterate_succ_j, composite_j]
  apply pullback.hom_ext <;> simp

variable {A}

/-- If `(p₁*I⁺) ^ a ≤ (p₂*I⁺) ^ b` for a dynamical compactification, its `n`-th iterate satisfies
the same inequality with the exponents `a ^ n` and `b ^ n`. -/
theorem iterate_positive_pow_le {a b : ℕ}
    (h : A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b) :
    A.positive.comap (A.iterate n).fst ^ a ^ n ≤ A.positive.comap (A.iterate n).snd ^ b ^ n := by
  rw [iterate_fst, iterate_snd]
  exact comap_iterate_l_pow_le h n

/-- If `(p₂*I⁻) ^ a ≤ (p₁*I⁻) ^ b` for a dynamical compactification, its `n`-th iterate satisfies
the same inequality with the exponents `a ^ n` and `b ^ n`. -/
theorem iterate_negative_pow_le {a b : ℕ}
    (h : A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b) :
    A.negative.comap (A.iterate n).snd ^ a ^ n ≤ A.negative.comap (A.iterate n).fst ^ b ^ n := by
  rw [iterate_fst, iterate_snd]
  exact comap_iterate_r_pow_le h n

variable {n}

/-- The iterates of a strict dynamical compactification are strict, for `n ≠ 0`. -/
theorem IsStrictDynamical.iterate (hA : A.IsStrictDynamical) (hn : n ≠ 0) :
    (A.iterate n).IsStrictDynamical := by
  rw [isStrictDynamical_iff] at hA ⊢
  obtain ⟨a, b, ha, hab, hpos, hneg⟩ := hA
  exact ⟨a ^ n, b ^ n, Nat.pow_pos ha, Nat.pow_lt_pow_left hab hn, iterate_positive_pow_le n hpos,
    iterate_negative_pow_le n hneg⟩

/-- The iterates of a compact dynamical compactification are compact, for `n ≠ 0`. -/
theorem IsCompactDynamical.iterate (hA : A.IsCompactDynamical) (hn : n ≠ 0) :
    (A.iterate n).IsCompactDynamical := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [isCompactDynamical_iff] at hA ⊢
  rw [iterate_succ_fst, iterate_succ_snd, iterate_fst, iterate_positive, iterate_negative]
  exact ⟨support_comap_comp_subset_interior_right pullback.condition
      (support_comap_iterate_r_le A.expanded n) hA.1,
    support_comap_comp_subset_interior_left pullback.condition.symm hA.2
      (support_comap_iterate_l_le A.contracted n)⟩

end Iterate

end TauCeti.DynamicalCompactification
