/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Frobenius
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Frobenius
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Points
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# The Verschiebung of a smooth commutative group scheme

Let `S` be a scheme of characteristic `p` and `G` a smooth commutative group scheme over `S`, with
relative Frobenius `F : G ⟶ G^{(p)}`. The kernel of `F` is a finite locally free group scheme with
trivial relative Frobenius, so it is killed by `p`. As `F` is finite, flat and surjective,
multiplication by `p` on `G` therefore factors through `F` as `[p] = F ≫ V` for a unique
homomorphism `V : G^{(p)} ⟶ G`, the *Verschiebung* of `G`. It satisfies `V ≫ F = [p]` on `G^{(p)}`,
is natural in `G` and commutes with base change.

If `G` is smooth of relative dimension `g`, then `F` has degree `p ^ g`. When `[p]` is an isogeny of
degree `p ^ g * d`, it follows that `V` is an isogeny of degree `d`, and that `G` has at most `d`
points killed by `p` with values in a field, because `F` is injective on such points and maps them
to the kernel of `V`. For an abelian scheme of relative dimension `g` one has `d = p ^ g`.

## Main definitions

* `TauCeti.GroupScheme.verschiebung G p hS`: the Verschiebung `G^{(p)} ⟶ G`.

## Main results

* `TauCeti.GroupScheme.kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one`: the Frobenius kernel is
  killed by `p`.
* `TauCeti.GroupScheme.relativeFrobeniusCommGrpHom_comp_verschiebung` and
  `TauCeti.GroupScheme.verschiebung_comp_relativeFrobeniusCommGrpHom`: `F ≫ V = [p]` and
  `V ≫ F = [p]`; `TauCeti.GroupScheme.eq_verschiebung`: the first identity characterises `V`.
* `TauCeti.GroupScheme.verschiebung_naturality`: homomorphisms commute with the Verschiebung.
* `TauCeti.GroupScheme.verschiebung_pullback_left_comp_fst`: the Verschiebung commutes with base
  change.
* `TauCeti.GroupScheme.isIsogeny_verschiebung` and
  `TauCeti.GroupScheme.isogenyOfDegree_verschiebung`: the Verschiebung is an isogeny if `[p]` is
  one, and its degree.
* `TauCeti.GroupScheme.natCard_ker_zpowGroupHom_le_of_isogenyOfDegree`: the bound on the points
  killed by `p`.

## References

* R. Pink, *Finite group schemes*, §14.
* M. Demazure, A. Grothendieck, *SGA 3*, Exposé VII_A, §4.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 11.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : CommGrp (Over S)) [Smooth G.X.hom] (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-- **The Frobenius kernel is killed by `p`.** The kernel of the relative Frobenius of a smooth
commutative group scheme, which is finite locally free, is killed by `p`. -/
theorem kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one :
    (kernel.ι (S.relativeFrobeniusCommGrpHom p hS G).hom).hom.hom ^ p = 1 := by
  let F := (S.relativeFrobeniusCommGrpHom p hS G).hom
  have hF : IsIsogeny F := isIsogeny_relativeFrobeniusCommGrpHom G p hS
  have := hF.isFinite
  have := hF.flat
  have : LocallyOfFinitePresentation F.hom.hom.left := by
    rw [Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
    exact Scheme.Hom.locallyOfFinitePresentation_relativeFrobenius G.X.hom p hS
  -- The relative Frobenius of the kernel is trivial, since that of `G` is trivial on it.
  have h0 : S.relativeFrobeniusGrpHom p hS (kernel F) = 0 := by
    refine Scheme.relativeFrobeniusGrpHom_eq_zero_of_mono (kernel.ι F) ?_
    rw [← Scheme.relativeFrobeniusCommGrpHom_hom]
    -- the group scheme underlying the Frobenius twist of `G`, the target of `F`, is the Frobenius
    -- twist of `G.toGrp`, by unfolding `mapCommGrp`
    exact kernel.condition F
  refine kernel_ι_pow_eq_one_of_ofKernel F
    (AlgebraicGeometry.FiniteFlatCommGroupScheme.pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero _
      (hS := hS) ?_ _)
  rwa [AlgebraicGeometry.FiniteFlatCommGroupScheme.grpMk_ofKernel]

/-- **The Verschiebung** `V : G^{(p)} ⟶ G` of a smooth commutative group scheme `G` over a scheme of
characteristic `p`: the factorisation of multiplication by `p` through the relative Frobenius
`F : G ⟶ G^{(p)}`. It is the unique homomorphism with `F ≫ V = [p]`
(`relativeFrobeniusCommGrpHom_comp_verschiebung`, `eq_verschiebung`). -/
noncomputable def verschiebung : (Over.pullback (S.frobenius p hS)).mapCommGrp.obj G ⟶ G :=
  natCastFactorization (S.relativeFrobeniusCommGrpHom p hS G)
    (isIsogeny_relativeFrobeniusCommGrpHom G p hS)
    (kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one G p hS)

/-- The Verschiebung is the factorisation of multiplication by `p` through the relative Frobenius,
in the sense of `natCastFactorization`. -/
theorem verschiebung_def : verschiebung G p hS =
    natCastFactorization (S.relativeFrobeniusCommGrpHom p hS G)
      (isIsogeny_relativeFrobeniusCommGrpHom G p hS)
      (kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one G p hS) :=
  (rfl)

/-- **`F ≫ V = [p]`**: the relative Frobenius followed by the Verschiebung is multiplication by `p`
on `G`. -/
@[reassoc (attr := simp)]
theorem relativeFrobeniusCommGrpHom_comp_verschiebung :
    S.relativeFrobeniusCommGrpHom p hS G ≫ verschiebung G p hS = (p : End G).asHom := by
  rw [verschiebung_def, comp_natCastFactorization]

/-- The identity `F ≫ V = [p]` for the underlying morphisms of schemes. The middle object is the
underlying scheme of `(Over.pullback _).mapCommGrp.obj G`, the source of `V`, as in the composites
which `simp` meets. -/
@[simp]
theorem relativeFrobenius_comp_verschiebung_left :
    CategoryStruct.comp (Y := ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G).X.left)
        (G.X.hom.relativeFrobenius p hS) (verschiebung G p hS).hom.hom.hom.left =
      (p : End G).asHom.hom.hom.hom.left := by
  rw [← Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
  -- the underlying scheme of the Frobenius twist `(Over.pullback _).mapCommGrp.obj G` is
  -- `pullback G.X.hom (S.frobenius p hS)`, by unfolding `mapCommGrp` and `Over.pullback`
  exact congrArg (fun k ↦ k.hom.hom.hom.left) (relativeFrobeniusCommGrpHom_comp_verschiebung G p hS)

/-- The identity `F ≫ V = [p]` for the underlying morphisms of schemes, composed with a further
morphism. It is not generated by `reassoc`, which would change the middle object. -/
@[simp]
theorem relativeFrobenius_comp_verschiebung_left_assoc {Z : Scheme.{u}} (h : G.X.left ⟶ Z) :
    CategoryStruct.comp (Y := ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G).X.left)
        (G.X.hom.relativeFrobenius p hS) ((verschiebung G p hS).hom.hom.hom.left ≫ h) =
      (p : End G).asHom.hom.hom.hom.left ≫ h := by
  rw [← relativeFrobenius_comp_verschiebung_left G p hS]
  exact (Category.assoc _ _ _).symm

/-- **`V ≫ F = [p]`**: the Verschiebung followed by the relative Frobenius is multiplication by `p`
on the Frobenius twist `G^{(p)}`. -/
@[reassoc (attr := simp)]
theorem verschiebung_comp_relativeFrobeniusCommGrpHom :
    verschiebung G p hS ≫ S.relativeFrobeniusCommGrpHom p hS G =
      (p : End ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G)).asHom := by
  rw [verschiebung_def, natCastFactorization_comp]

/-- The identity `V ≫ F = [p]` for the underlying morphisms of schemes. The last object is the
underlying scheme of `(Over.pullback _).mapCommGrp.obj G`, the target of `F`, as in the composites
which `simp` meets. -/
@[simp]
theorem verschiebung_left_comp_relativeFrobenius :
    CategoryStruct.comp (Z := ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G).X.left)
        (verschiebung G p hS).hom.hom.hom.left (G.X.hom.relativeFrobenius p hS) =
      (p : End ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G)).asHom.hom.hom.hom.left := by
  rw [← Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
  -- the underlying scheme of the Frobenius twist `(Over.pullback _).mapCommGrp.obj G` is
  -- `pullback G.X.hom (S.frobenius p hS)`, by unfolding `mapCommGrp` and `Over.pullback`
  exact congrArg (fun k ↦ k.hom.hom.hom.left) (verschiebung_comp_relativeFrobeniusCommGrpHom G p hS)

/-- The identity `V ≫ F = [p]` for the underlying morphisms of schemes, composed with a further
morphism. It is not generated by `reassoc`, for the same reason as
`relativeFrobenius_comp_verschiebung_left_assoc`. -/
@[simp]
theorem verschiebung_left_comp_relativeFrobenius_assoc {Z : Scheme.{u}}
    (h : ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G).X.left ⟶ Z) :
    (verschiebung G p hS).hom.hom.hom.left ≫
        CategoryStruct.comp (Y := ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G).X.left)
          (G.X.hom.relativeFrobenius p hS) h =
      (p : End ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj G)).asHom.hom.hom.hom.left ≫
        h := by
  rw [← verschiebung_left_comp_relativeFrobenius G p hS]
  exact (Category.assoc _ _ _).symm

variable {G p hS}

/-- The Verschiebung is the only homomorphism `G^{(p)} ⟶ G` whose composite with the relative
Frobenius is multiplication by `p` on `G`. -/
theorem eq_verschiebung {g : (Over.pullback (S.frobenius p hS)).mapCommGrp.obj G ⟶ G}
    (hg : S.relativeFrobeniusCommGrpHom p hS G ≫ g = (p : End G).asHom) :
    g = verschiebung G p hS := by
  rw [verschiebung_def]
  exact eq_natCastFactorization _ _ _ g hg

section Functoriality

/-- **The Verschiebung is natural**: every homomorphism of smooth commutative group schemes commutes
with it. -/
@[reassoc]
theorem verschiebung_naturality {H : CommGrp (Over S)} [Smooth H.X.hom] (f : G ⟶ H) :
    (Over.pullback (S.frobenius p hS)).mapCommGrp.map f ≫ verschiebung H p hS =
      verschiebung G p hS ≫ f := by
  have := (isIsogeny_relativeFrobeniusCommGrpHom G p hS).commGrp_epi
  rw [← cancel_epi (S.relativeFrobeniusCommGrpHom p hS G),
    ← Scheme.relativeFrobeniusCommGrpHom_naturality_assoc,
    relativeFrobeniusCommGrpHom_comp_verschiebung,
    relativeFrobeniusCommGrpHom_comp_verschiebung_assoc, End.natCast_asHom_comp]

variable (G hS) in
/-- **The Verschiebung commutes with base change.** For `f : T ⟶ S`, the Verschiebung of the base
change `G ×_S T` lies over that of `G`, for the projections to `G^{(p)}` and to `G` from the
Frobenius twist of `G ×_S T` and from `G ×_S T`. -/
@[reassoc]
theorem verschiebung_pullback_left_comp_fst {T : Scheme.{u}} (f : T ⟶ S) :
    (verschiebung ((Over.pullback f).mapCommGrp.obj G) p
        (Scheme.natCast_eq_zero_of_hom f hS)).hom.hom.hom.left ≫ pullback.fst G.X.hom f =
      G.X.hom.frobeniusTwistMap p hS f ≫ (verschiebung G p hS).hom.hom.hom.left := by
  let hT := Scheme.natCast_eq_zero_of_hom f hS
  let G' := (Over.pullback f).mapCommGrp.obj G
  -- `F ≫ V = [p]` on the base change `G'`, whose structure morphism is `pullback.snd G.X.hom f`
  -- by unfolding `mapCommGrp` and `Over.pullback`.
  have hG' : (pullback.snd G.X.hom f).relativeFrobenius p hT ≫
      (verschiebung G' p hT).hom.hom.hom.left =
        ((Over.pullback f).map (p : End G).asHom.hom.hom.hom).left :=
    (relativeFrobenius_comp_verschiebung_left G' p hT).trans
      (congrArg (fun k ↦ k.hom.hom.hom.left) ((Over.pullback f).mapCommGrp_map_natCast G p).symm)
  -- Both sides agree after the relative Frobenius of the base change, a faithfully flat morphism.
  have := (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius (pullback.snd G.X.hom f) p
    hT).surjective
  have := Flat.epi_of_flat_of_surjective ((pullback.snd G.X.hom f).relativeFrobenius p hT)
  apply (cancel_epi ((pullback.snd G.X.hom f).relativeFrobenius p hT)).mp
  have hr : (pullback.snd G.X.hom f).relativeFrobenius p hT ≫ G.X.hom.frobeniusTwistMap p hS f ≫
      (verschiebung G p hS).hom.hom.hom.left =
        pullback.fst G.X.hom f ≫ (p : End G).asHom.hom.hom.hom.left :=
    (Scheme.Hom.relativeFrobenius_frobeniusTwistMap_assoc ..).trans
      (congrArg (pullback.fst G.X.hom f ≫ ·) (relativeFrobenius_comp_verschiebung_left G p hS))
  have hl : ((Over.pullback f).map (p : End G).asHom.hom.hom.hom).left ≫ pullback.fst G.X.hom f =
      pullback.fst G.X.hom f ≫ (p : End G).asHom.hom.hom.hom.left :=
    (congrArg (· ≫ pullback.fst G.X.hom f) (Over.pullback_map_left ..)).trans
      (pullback.lift_fst _ _ _)
  -- The source of `V` on `G'` is the Frobenius twist of `pullback.snd G.X.hom f` by the same
  -- unfolding, so the identities are composed by `trans` instead of rewriting.
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst G.X.hom f) hG').trans (hl.trans hr.symm))

end Functoriality

section Degree

variable (hS) in
/-- **The Verschiebung is an isogeny** if multiplication by `p` on `G` is one, for instance if `G`
is an abelian scheme. -/
theorem isIsogeny_verschiebung (h : IsIsogeny (p : End G).asHom.hom) :
    IsIsogeny (verschiebung G p hS).hom := by
  rw [verschiebung_def]
  exact isIsogeny_natCastFactorization _ _ _ h

variable (hS) in
/-- **The degree of the Verschiebung.** Let `G` be a commutative group scheme which is smooth of
relative dimension `g`. If multiplication by `p` on `G` is an isogeny of degree `p ^ g * d`, then
the Verschiebung is an isogeny of degree `d`. -/
theorem isogenyOfDegree_verschiebung (g : ℕ) [SmoothOfRelativeDimension g G.X.hom] {d : ℕ}
    (h : IsogenyOfDegree (p : End G).asHom.hom (p ^ g * d)) :
    IsogenyOfDegree (verschiebung G p hS).hom d := by
  rw [verschiebung_def]
  exact isogenyOfDegree_natCastFactorization _ _
    (isogenyOfDegree_relativeFrobeniusCommGrpHom G p hS g) h

omit [Smooth G.X.hom] in
/-- **The Frobenius bound on the points killed by `p`.** Let `G` be a commutative group scheme over
a scheme `S` of characteristic `p`, smooth of relative dimension `g`, on which multiplication by `p`
is an isogeny of degree `p ^ g * d`. Then `G` has at most `d` points killed by `p` with values in
any field `Ω` over `S`: the relative Frobenius embeds them into the points of the kernel of the
Verschiebung, which has degree `d`. These points form a finite group by `finite_ker_monoidHom`. -/
theorem natCard_ker_zpowGroupHom_le_of_isogenyOfDegree (hS : (p : Γ(S, ⊤)) = 0) (g : ℕ)
    [SmoothOfRelativeDimension g G.X.hom] {d : ℕ}
    (h : IsogenyOfDegree (p : End G).asHom.hom (p ^ g * d)) {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ S) :
    Nat.card (zpowGroupHom (p : ℤ) : (Over.mk t ⟶ G.X) →* (Over.mk t ⟶ G.X)).ker ≤ d := by
  have := SmoothOfRelativeDimension.smooth g G.X.hom
  have hV := isogenyOfDegree_verschiebung hS g h
  have := hV.isIsogeny.isFinite
  have := hV.isIsogeny.flat
  let F := IsMonHom.monoidHom (S.relativeFrobeniusCommGrpHom p hS G).hom.hom.hom (Over.mk t)
  let V := IsMonHom.monoidHom (verschiebung G p hS).hom.hom.hom (Over.mk t)
  -- The relative Frobenius is universally injective, so it is injective on field-valued points.
  have hF : Function.Injective F := fun x y hxy ↦ by
    have hinj : UniversallyInjective
        (S.relativeFrobeniusCommGrpHom p hS G).hom.hom.hom.left := by
      rw [Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
      exact (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius _ p hS).universallyInjective
    refine Over.OverMorphism.ext (((tfae_universallyInjective _).out 1 2 rfl rfl).1 hinj Ω ?_)
    simpa only [F, IsMonHom.monoidHom_apply, Over.comp_left] using congrArg Over.Hom.left hxy
  -- Multiplication by `p` on points is the Frobenius followed by the Verschiebung.
  have hFV : (zpowGroupHom (p : ℤ) : (Over.mk t ⟶ G.X) →* (Over.mk t ⟶ G.X)) = V.comp F := by
    rw [← CommGrp.monoidHom_intCast_hom_hom_hom, Int.cast_natCast]
    simp only [V, F, ← IsMonHom.monoidHom_comp, ← Grp.comp_hom_hom, ← CommGrp.comp_hom,
      relativeFrobeniusCommGrpHom_comp_verschiebung]
  have : Finite V.ker := finite_ker_monoidHom _ t
  rw [hFV, ← MonoidHom.comap_ker]
  calc Nat.card (V.ker.comap F) ≤ Nat.card V.ker :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_comap_dvd_of_injective _ _ hF)
    _ ≤ degree (verschiebung G p hS).hom (t default) :=
        natCard_ker_monoidHom_le_degree _ t
    _ = d := hV.degree_eq _

end Degree

end TauCeti.GroupScheme
