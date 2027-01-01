/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.Tower
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf

/-!
# The determinant of the universal quotient is relatively ample

Let `E` be a quasi-coherent module on a scheme `X` and `k` a natural number. The Plücker embedding
`G(k, E) ⟶ P(⋀ᵏ E)` pulls `𝒪(1)` back to the determinant of the universal quotient of rank `k`.
Hence this determinant is relatively ample over `X` if `G(k, E)` is quasi-compact over `X`, for
instance if `E` is of finite type. More generally, let `q : g^* E ⟶ Q` be a quotient of rank `k` on
a scheme `g : T ⟶ X` quasi-compact over `X`. If the morphism `T ⟶ G(k, E)` defined by `q` is affine,
then `det Q` is relatively ample over `X`. This applies for instance to closed subschemes of
Grassmannians and to their perfections.

Consider now a tower `⋯ ⟶ F 1 ⟶ F 0` in which `F (i + 1)` is affine over a relative Grassmannian
`G(k i, E i)` over `F i`, for example an iterated bundle of Grassmannians, of closed subschemes of
Grassmannians, or of their perfections. A product of powers of the determinants of the universal
quotients is ample on `F m` if the exponents of the lower stages are large enough compared to those
of the higher ones, and the factor from `F 0` is ample.

## Main results

All are in the namespace `AlgebraicGeometry.Scheme.Modules`.

* `Hom.pullback_pluckerEmbedding_mk_twistingSheaf` and `pullback_pluckerEmbedding_mk_twistingSheaf`:
  the Plücker embedding pulls `𝒪(1)` back to the class of the determinant of the quotient, for the
  point defined by a quotient and for the universal quotient.
* `isRelativelyAmple_pullback_det_grassmannianUniversalQuotient`: the pullback of the determinant of
  the universal quotient along an affine morphism is relatively ample.
* `Hom.isRelativelyAmple_det`: the determinant of a quotient defining an affine morphism to the
  Grassmannian is relatively ample.
* `isRelativelyAmple_det_grassmannianUniversalQuotient`: the determinant of the universal quotient
  is relatively ample.
* `exists_forall_isRelativelyAmple_det_of_tower` and `exists_forall_isAmple_det_of_tower`: weighted
  products of determinants on a tower are relatively ample, respectively ample.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Plücker embedding.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 8.9, for its use on iterated Grassmannian bundles.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Quotient

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ} {g : T ⟶ X}
  {Q : FiniteLocallyFreeSheaf T} (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)

/-- **The Plücker embedding pulls `𝒪(1)` back to the determinant, on classes.** The point of
`P(⋀ᵏ E)` defined by a quotient `q : g^* E ⟶ Q` of rank `k` pulls the class of `𝒪(1)` back to the
class of `det Q`. -/
theorem Hom.pullback_pluckerEmbedding_mk_twistingSheaf :
    LineBundleClass.pullback (q.grassmannianClassifyingHom hk ≫ pluckerEmbedding E k)
        (.mk (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1)) = .mk Q.det := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ q.pluckerEmbeddingTwistIso hk ≪≫
    eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q) ≪≫
      (_root_.TauCeti.AlgebraicGeometry.locallyConstantExteriorPowerIso Q.rank hk).symm.app Q.obj ≪≫
        eqToIso (FiniteLocallyFreeSheaf.det_obj Q).symm⟩

variable (E k) in
/-- The Plücker embedding of `G(k, E)` pulls the class of `𝒪(1)` back to the class of the
determinant of the universal quotient. -/
theorem pullback_pluckerEmbedding_mk_twistingSheaf :
    LineBundleClass.pullback (pluckerEmbedding E k)
        (.mk (projectiveBundle.twistingSheaf X ((exteriorPower k).obj E) 1)) =
      .mk (grassmannianUniversalQuotient E k).det := by
  simpa only [grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.id_comp] using
    (grassmannianUniversalQuotientπ E k).pullback_pluckerEmbedding_mk_twistingSheaf
      (rank_grassmannianUniversalQuotient E k)

/-- **The pullback of the determinant of the universal quotient along an affine morphism is
relatively ample.** Let `g : T ⟶ X` be quasi-compact and let `c : T ⟶ G(k, E)` be an affine morphism
over `X`, for instance a closed immersion or the projection from the perfection. Then the pullback
along `c` of the determinant of the universal quotient of rank `k` is relatively ample over `X`. -/
theorem isRelativelyAmple_pullback_det_grassmannianUniversalQuotient (c : T ⟶ grassmannian E k)
    [IsAffineHom c] [QuasiCompact g] (hc : c ≫ grassmannianToBase E k = g) :
    (LineBundleClass.pullback c
      (.mk (grassmannianUniversalQuotient E k).det)).IsRelativelyAmple g := by
  rw [← pullback_pluckerEmbedding_mk_twistingSheaf, LineBundleClass.pullback_comp]
  have hg : (c ≫ pluckerEmbedding E k) ≫
      projectiveBundle.projection X ((exteriorPower k).obj E) = g := by simp [hc]
  have : QuasiCompact ((c ≫ pluckerEmbedding E k) ≫
    projectiveBundle.projection X ((exteriorPower k).obj E)) := by rwa [hg]
  simpa only [hg] using isRelativelyAmple_pullback_twistingSheaf _ _
    (c ≫ pluckerEmbedding E k) one_pos

/-- Let `q : g^* E ⟶ Q` be a quotient of rank `k` on a scheme `g : T ⟶ X` quasi-compact over `X`. If
the morphism `T ⟶ G(k, E)` defined by `q` is affine, then `det Q` is relatively ample over `X`. -/
theorem Hom.isRelativelyAmple_det [QuasiCompact g] [IsAffineHom (q.grassmannianClassifyingHom hk)] :
    (LineBundleClass.mk Q.det).IsRelativelyAmple g := by
  rw [← q.pullback_pluckerEmbedding_mk_twistingSheaf hk, ← LineBundleClass.pullback_comp,
    Modules.pullback_pluckerEmbedding_mk_twistingSheaf]
  exact isRelativelyAmple_pullback_det_grassmannianUniversalQuotient _
    (q.grassmannianClassifyingHom_toBase hk)

end Quotient

/-- **The determinant of the universal quotient of a relative Grassmannian is relatively ample.**
The Grassmannian `G(k, E)` has to be quasi-compact over the base, which holds if `E` is of finite
type. -/
theorem isRelativelyAmple_det_grassmannianUniversalQuotient {X : Scheme.{u}} (E : X.Modules)
    [E.IsQuasicoherent] (k : ℕ) [QuasiCompact (grassmannianToBase E k)] :
    (LineBundleClass.mk (grassmannianUniversalQuotient E k).det).IsRelativelyAmple
      (grassmannianToBase E k) := by
  simpa only [LineBundleClass.pullback_id] using
    isRelativelyAmple_pullback_det_grassmannianUniversalQuotient (𝟙 _) (Category.id_comp _)

section Tower

variable (F : ℕᵒᵖ ⥤ Scheme.{u}) {m : ℕ} (E : ∀ i : Fin m, (F.obj (op i)).Modules)
  [∀ i, (E i).IsQuasicoherent] (k : Fin m → ℕ)
  (c : ∀ i : Fin m, F.obj (op (i + 1)) ⟶ grassmannian (E i) (k i))
  {b : LineBundleClass (F.obj (op 0))} [∀ i, IsAffineHom (c i)]
  [∀ i : Fin m, QuasiCompact (F.map (homOfLE (Nat.le_succ i)).op)]
  (hcF : ∀ i, c i ≫ grassmannianToBase (E i) (k i) = F.map (homOfLE (Nat.le_succ i)).op)

include hcF

/-- **Weighted determinants on a tower over Grassmannians are relatively ample.** Let
`⋯ ⟶ F 1 ⟶ F 0 ⟶ T` be a tower of schemes over a quasi-compact scheme `T` and let `m` be a natural
number. For `i < m`, let `F (i + 1)` be quasi-compact over `F i`, with an affine morphism
`F (i + 1) ⟶ G(k i, E i)` over `F i` to the Grassmannian of rank-`k i` quotients of a quasi-coherent
module `E i` on `F i`. Let `b` be a class on `F 0` relatively ample over `T`. Then there is a
constant `C` such that the product of the pullbacks to `F m` of `b ^ w 0` and of the `w (i + 1)`-st
powers of the determinants of the universal quotients of rank `k i`, for `i < m`, is relatively
ample over `T` whenever `w m > 0` and `C * w (i + 1) ≤ w i` for all `i < m`. If `F 0` is affine over
`T`, one can take `b = 1`. -/
theorem exists_forall_isRelativelyAmple_det_of_tower {T : Scheme.{u}} [CompactSpace T]
    (g : F.obj (op 0) ⟶ T) (hb : b.IsRelativelyAmple g) :
    ∃ C : ℕ, ∀ w : ℕ → ℕ, 0 < w m → (∀ i < m, C * w (i + 1) ≤ w i) →
      (LineBundleClass.pullback (F.map (homOfLE m.zero_le).op) b ^ w 0 *
        ∏ i : Fin m, LineBundleClass.pullback (F.map (homOfLE i.is_lt).op)
          (LineBundleClass.pullback (c i)
            (.mk (grassmannianUniversalQuotient (E i) (k i)).det)) ^ w (i + 1)).IsRelativelyAmple
              (F.map (homOfLE m.zero_le).op ≫ g) :=
  LineBundleClass.exists_forall_isRelativelyAmple_pullback_pow_mul_prod F g hb
    fun i ↦ isRelativelyAmple_pullback_det_grassmannianUniversalQuotient (c i) (hcF i)

/-- **Weighted determinants on a tower over Grassmannians are ample.** Let `⋯ ⟶ F 1 ⟶ F 0` be a
tower of schemes and let `m` be a natural number. For `i < m`, let `F (i + 1)` be quasi-compact over
`F i`, with an affine morphism `F (i + 1) ⟶ G(k i, E i)` over `F i` to the Grassmannian of
rank-`k i` quotients of a quasi-coherent module `E i` on `F i`. Let `b` be an ample class on `F 0`.
Then there is a constant `C` such that the product of the pullbacks to `F m` of `b ^ w 0` and of the
`w (i + 1)`-st powers of the determinants of the universal quotients of rank `k i`, for `i < m`, is
ample whenever `w m > 0` and `C * w (i + 1) ≤ w i` for all `i < m`. If `F 0` is quasi-affine, one
can take `b = 1`. -/
theorem exists_forall_isAmple_det_of_tower (hb : b.IsAmple) :
    ∃ C : ℕ, ∀ w : ℕ → ℕ, 0 < w m → (∀ i < m, C * w (i + 1) ≤ w i) →
      (LineBundleClass.pullback (F.map (homOfLE m.zero_le).op) b ^ w 0 *
        ∏ i : Fin m, LineBundleClass.pullback (F.map (homOfLE i.is_lt).op)
          (LineBundleClass.pullback (c i)
            (.mk (grassmannianUniversalQuotient (E i) (k i)).det)) ^ w (i + 1)).IsAmple :=
  LineBundleClass.exists_forall_isAmple_pullback_pow_mul_prod F hb
    fun i ↦ isRelativelyAmple_pullback_det_grassmannianUniversalQuotient (c i) (hcF i)

end Tower

end AlgebraicGeometry.Scheme.Modules
